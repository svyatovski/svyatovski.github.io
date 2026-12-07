
'use strict';
window.Cherep = window.Cherep || {};
/* ===== 54_maps.js ===== */
/* ============================================================
   Maps — каркас генерации карт (детерминированно по seed, с валидацией и повтором).
   Три этапа: ПЛАН (дороги, участки, здания, реквизит — только описание) → РЕЛЬЕФ (площадки под здания, воронки,
   выравнивание под дорогами, роспись текстуры земли) → НАПОЛНЕНИЕ (здания/клоны, реквизит, растительность, трава, якоря игры).
   Раскладки карт — 55_gostomel.js, 56_bakhmut.js (регистрируются через Maps.reg).
   Сетка занятости: 1 м (флаги OC), сетка материалов земли: 1 м (MT.*) — для звука/декалей/следов.
   ============================================================ */
const Maps = (() => {
  const defs = {};
  const OC = { ROAD: 1, BLD: 2, LOT: 4, FENCE: 8, PROP: 16, WALK: 32, TREE: 64, KEEP: 128 };
  const nextTick = () => new Promise(r => setTimeout(r, 0));
  const rgba = (h, a) => 'rgba(' + ((h >> 16) & 255) + ',' + ((h >> 8) & 255) + ',' + (h & 255) + ',' + (a === undefined ? 1 : a) + ')';
  const hexs = h => '#' + (h | 0x1000000).toString(16).slice(1);
  const mix3 = (a, b, k) => [a[0] + (b[0] - a[0]) * k, a[1] + (b[1] - a[1]) * k, a[2] + (b[2] - a[2]) * k];
  const rgbOf = h => [(h >> 16) & 255, (h >> 8) & 255, h & 255];
  const _bi = {};
  let cur = null, grassMat = null, grassGeo = null;

  /* ------------------------------------------------------------
     Контекст планировщика
     ------------------------------------------------------------ */
  /** Прореживание реквизита: меньше машин, мусора и завалов (доля, которая остаётся). Решение детерминировано позицией — карта на одном зерне не меняется. */
  const PROP_KEEP = { car: 0.3, carWreck: 0.3, truck: 0.5, busWreck: 0.5, tires: 0.15, barrel: 0.2, barrelRed: 0.25, crate: 0.25, pallets: 0.2, trashBin: 0.4, dumpster: 0.5, rubbleS: 0.15, rubbleM: 0.2, rubbleL: 0.3, debrisFlat: 0.1 };
  function keepRoll(x, z, name) {
    let h = Math.imul(Math.round(x * 8) | 0, 73856093) ^ Math.imul(Math.round(z * 8) | 0, 19349663);
    for (let i = 0; i < name.length; i++) h = Math.imul(h ^ name.charCodeAt(i), 16777619);
    h = Math.imul(h ^ (h >>> 15), 2246822519); h = Math.imul(h ^ (h >>> 13), 3266489917); h ^= h >>> 16;
    return (h >>> 0) / 4294967296;
  }
  class MapCtx {
    constructor(def, seed) {
      this.def = def; this.seed = seed; this.rng = new Rng(seed);
      const h = def.half; this.half = h; this.x0 = -h; this.z0 = -h; this.x1 = h; this.z1 = h; this.W = 2 * h;
      this.occ = new Uint8Array(this.W * this.W); this.mat = new Uint8Array(this.W * this.W).fill(def.baseMat);
      this.details = []; this.roads = []; this.pads = []; this.craters = []; this.plans = []; this.jobs = []; this.paintOps = []; this.rects = []; this.tpls = new Map();
      this.spawns = [[], []]; this.bases = []; this.caps = []; this.pickups = []; this.bmps = [[], []]; this.anchors = []; this.landmarks = [];
      this.amp = def.amp; this.hseed = (seed * 7 + 13) | 0; this.group = null; this.stats = { bld: 0, props: 0, trees: 0, fences: 0 };
      this.zones = def.zones || {};
    }
    /* ---------- занятость ---------- */
    _i(x, z) { const i = Math.floor(x - this.x0), j = Math.floor(z - this.z0); return i < 0 || j < 0 || i >= this.W || j >= this.W ? -1 : j * this.W + i; }
    occAt(x, z) { const k = this._i(x, z); return k < 0 ? 255 : this.occ[k]; }
    mark(x0, z0, x1, z1, f) {
      const i0 = Math.max(0, Math.floor(x0 - this.x0)), i1 = Math.min(this.W - 1, Math.floor(x1 - this.x0 - 1e-6)), j0 = Math.max(0, Math.floor(z0 - this.z0)), j1 = Math.min(this.W - 1, Math.floor(z1 - this.z0 - 1e-6));
      for (let j = j0; j <= j1; j++) for (let i = i0; i <= i1; i++) this.occ[j * this.W + i] |= f;
    }
    free(x0, z0, x1, z1, mask) {
      const i0 = Math.floor(x0 - this.x0), i1 = Math.floor(x1 - this.x0 - 1e-6), j0 = Math.floor(z0 - this.z0), j1 = Math.floor(z1 - this.z0 - 1e-6);
      if (i0 < 0 || j0 < 0 || i1 >= this.W || j1 >= this.W) return false;
      for (let j = j0; j <= j1; j++) for (let i = i0; i <= i1; i++) if (this.occ[j * this.W + i] & mask) return false;
      return true;
    }
    markC(x, z, r, f) { this.mark(x - r, z - r, x + r, z + r, f); }
    freeC(x, z, r, mask) { return this.free(x - r, z - r, x + r, z + r, mask); }
    matRect(x0, z0, x1, z1, m) {
      const i0 = Math.max(0, Math.floor(x0 - this.x0)), i1 = Math.min(this.W - 1, Math.floor(x1 - this.x0 - 1e-6)), j0 = Math.max(0, Math.floor(z0 - this.z0)), j1 = Math.min(this.W - 1, Math.floor(z1 - this.z0 - 1e-6));
      for (let j = j0; j <= j1; j++) for (let i = i0; i <= i1; i++) this.mat[j * this.W + i] = m;
    }
    matAt(x, z) { const k = this._i(x, z); return k < 0 ? this.def.baseMat : this.mat[k]; }
    inside(x, z, m) { m = m || 0; return x > this.x0 + m && x < this.x1 - m && z > this.z0 + m && z < this.z1 - m; }

    /* ---------- рельеф ---------- */
    baseH(x, z) {
      const e = smoothstep(0, 26, Math.min(x - this.x0, this.x1 - x, z - this.z0, this.z1 - z));
      const n = fbm(x * 0.011 + 17.3, z * 0.011 - 4.1, 3, this.hseed) - 0.5, m = fbm(x * 0.05, z * 0.05, 2, this.hseed + 99) - 0.5;
      return (n * 2 * this.amp + m * 0.45) * e;
    }
    /** Высота с дорогами (без площадок и воронок): площадки берут отсюда уровень. */
    height0(x, z) {
      let h = this.baseH(x, z);
      for (let q = 0; q < this.roads.length; q++) {
        const r = this.roads[q], ax = r.axis === 'x', d = ax ? Math.abs(z - r.c) : Math.abs(x - r.c), u = ax ? x : z;
        if (u < r.a0 - 4 || u > r.a1 + 4) continue;
        const k = 1 - smoothstep(r.w / 2 + 0.5 + r.walk, r.w / 2 + 7 + r.walk, d); if (k <= 0) continue;
        h += ((ax ? this.baseH(x, r.c) : this.baseH(r.c, z)) - h) * k;
      }
      return h;
    }
    height(x, z) {
      let h = this.height0(x, z);
      for (let q = 0; q < this.craters.length; q++) {
        const c = this.craters[q], dx = x - c.x, dz = z - c.z, d2 = dx * dx + dz * dz;
        if (d2 >= c.R2) continue;
        const d = Math.sqrt(d2) / c.r;
        if (d < 1) { const t = 1 - d * d; h -= c.depth * t * t; } else h += c.depth * 0.22 * Math.exp(-((d - 1.18) * (d - 1.18)) / 0.05);
      }
      for (let q = 0; q < this.pads.length; q++) {
        const p = this.pads[q], dx = Math.max(p.x0 - x, 0, x - p.x1), dz = Math.max(p.z0 - z, 0, z - p.z1);
        if (dx > p.blend || dz > p.blend) continue;
        const d = Math.hypot(dx, dz); if (d >= p.blend) continue;
        h += (p.h - h) * (1 - smoothstep(0, p.blend, d));
      }
      return h;
    }
    crater(x, z, r, depth) {
      if (!this.inside(x, z, r + 3)) return;
      this.craters.push({ x, z, r, depth: depth === undefined ? Math.min(1.3, r * 0.4) : depth, R2: (r * 1.6) * (r * 1.6) });
      this.matRect(x - r, z - r, x + r, z + r, MT.DIRT);
      this.paint(5, g => {
        const gr = g.createRadialGradient(x, z, r * 0.2, x, z, r * 2.1);
        gr.addColorStop(0, 'rgba(26,20,15,0.96)'); gr.addColorStop(0.45, 'rgba(38,30,22,0.82)'); gr.addColorStop(0.75, 'rgba(48,40,30,0.38)'); gr.addColorStop(1, 'rgba(48,40,30,0)');
        g.fillStyle = gr; g.beginPath(); g.arc(x, z, r * 2.1, 0, TAU); g.fill();
        const ra = new Rng((x * 73 + z * 31) | 0);
        for (let i = 0; i < 9; i++) { const a = ra.range(0, TAU), l = r * ra.range(1.3, 2.4); g.strokeStyle = 'rgba(24,20,16,0.45)'; g.lineWidth = ra.range(0.08, 0.22); g.beginPath(); g.moveTo(x + Math.cos(a) * r * 1.0, z + Math.sin(a) * r * 1.0); g.lineTo(x + Math.cos(a) * l, z + Math.sin(a) * l); g.stroke(); }
      });
    }

    /* ---------- дороги ---------- */
    roadRect(r) { return r.axis === 'x' ? [r.a0, r.c - r.w / 2, r.a1, r.c + r.w / 2] : [r.c - r.w / 2, r.a0, r.c + r.w / 2, r.a1]; }
    road(axis, c, w, kind, a0, a1, o) {
      o = o || {};
      const r = { axis, c, w, kind, a0, a1, walk: o.walk || 0, lines: !!o.lines, zebra: !!o.zebra, id: this.roads.length };
      this.roads.push(r);
      const rc = this.roadRect(r);
      this.mark(rc[0], rc[1], rc[2], rc[3], OC.ROAD); this.matRect(rc[0], rc[1], rc[2], rc[3], kind === 'asphalt' ? MT.ASPHALT : MT.DIRT);
      if (r.walk) for (const s of [-1, 1]) {
        const sr = this.walkRect(r, s);
        this.mark(sr[0], sr[1], sr[2], sr[3], OC.WALK); this.matRect(sr[0], sr[1], sr[2], sr[3], MT.CONC);
      }
      this.rects.push({ t: 'road', r: rc, k: kind, walk: r.walk, axis, c, w });
      this.paint(3, g => paintRoad(this, g, r, 0)); this.paint(3.5, g => paintRoad(this, g, r, 1));
      if (r.zebra) this.paint(4, g => paintZebra(this, g, r));
      return r;
    }
    /** Прямоугольник тротуара с стороны s (-1/+1) от оси. */
    walkRect(r, s) {
      const a = r.w / 2, b = r.w / 2 + r.walk;
      return r.axis === 'x' ? [r.a0, s < 0 ? r.c - b : r.c + a, r.a1, s < 0 ? r.c - a : r.c + b] : [s < 0 ? r.c - b : r.c + a, r.a0, s < 0 ? r.c - a : r.c + b, r.a1];
    }
    /** Расстояние до ближайшей дороги (по оси). */
    roadDist(x, z) {
      let best = 1e9;
      for (const r of this.roads) { const d = (r.axis === 'x' ? Math.abs(z - r.c) : Math.abs(x - r.c)) - r.w / 2; if (d < best) best = d; }
      return best;
    }
    /** Пересечения дорог (центры) для расстановки баррикад/зебр. */
    intersections() {
      const out = [];
      for (const a of this.roads) if (a.axis === 'x') for (const b of this.roads) if (b.axis === 'z' && b.c >= a.a0 && b.c <= a.a1 && a.c >= b.a0 && a.c <= b.a1) out.push({ x: b.c, z: a.c, ra: a, rb: b });
      return out;
    }

    /* ---------- здания ---------- */
    /** spec: {kind,x0,z0,w,d,floors,sections,style,ruin,face,furn,open,tpl:{key,variants},noPad,after:fn(b)}. */
    building(spec) {
      const p = { id: this.plans.length, spec, x0: spec.x0, z0: spec.z0, w: spec.w, d: spec.d, b: null, padH: 0 };
      this.plans.push(p);
      const m = 0.6;
      this.mark(spec.x0 - m, spec.z0 - m, spec.x0 + spec.w + m, spec.z0 + spec.d + m, OC.BLD);
      p.padH = this.height0(spec.x0 + spec.w / 2, spec.z0 + spec.d / 2);
      if (!spec.noPad) this.pads.push({ x0: spec.x0 - 1.4, z0: spec.z0 - 1.4, x1: spec.x0 + spec.w + 1.4, z1: spec.z0 + spec.d + 1.4, h: p.padH, blend: 5 });
      this.rects.push({ t: 'bld', r: [spec.x0, spec.z0, spec.x0 + spec.w, spec.z0 + spec.d], h: spec.floors });
      this.matRect(spec.x0 - 1, spec.z0 - 1, spec.x0 + spec.w + 1, spec.z0 + spec.d + 1, MT.CONC);
      this.paint(2, g => {          // отмостка вокруг здания
        g.fillStyle = rgba(this.def.palette.found || 0x77736a, 0.8); g.fillRect(spec.x0 - 0.9, spec.z0 - 0.9, spec.w + 1.8, spec.d + 1.8);
      });
      this.jobs.push({ st: 0, fn: () => this.instBuilding(p) });
      this.stats.bld++;
      return p;
    }
    instBuilding(p) {
      const s = p.spec, rng = this.rng.fork(p.id * 977 + 11), base = p.padH;
      const sp = { kind: s.kind, x0: s.x0, z0: s.z0, w: s.w, d: s.d, floors: s.floors, base, sections: s.sections, style: Object.assign({}, s.style), ruin: s.ruin || 0, furn: s.furn, open: s.open };
      let b;
      if (s.tpl) {
        const key = s.tpl.key + '|' + rng.int(0, (s.tpl.variants || 1) - 1) + '|r' + (s.ruin || 0), t = this.tpls.get(key);
        if (t) b = Buildings.clone(t, s.x0, s.z0, base, sp.style);
        else { b = Buildings.create(sp, rng); if (s.after) s.after(b, rng); Buildings.build(b, { keep: true }); this.tpls.set(key, b); }
      } else {
        b = Buildings.create(sp, rng);
        p.doorI = s.face ? Buildings.ensureDoor(b, s.face, rng, s.doorI) : -1;
        if (s.after) s.after(b, rng);
        Buildings.build(b);
      }
      p.b = b; b.plan = p;
      for (const d of Buildings.doorsOf(b)) this.markApron(d.x, d.z, d.nx, d.nz);
      return b;
    }
    /** Зона у двери (~2.6 м шириной, 3.4 м глубиной от наружной грани стены), куда нельзя ставить реквизит. */
    markApron(x, z, nx, nz) {
      const hw = 1.3, dp = 3.4, W = Buildings.WT;
      if (nz) this.mark(x - hw, nz < 0 ? z - W - dp : z + W, x + hw, nz < 0 ? z - W : z + W + dp, OC.KEEP);
      else this.mark(nx < 0 ? x - W - dp : x + W, z - hw, nx < 0 ? x - W : x + W + dp, z + hw, OC.KEEP);
    }

    _j(st, fn) { if (this.live) fn(); else this.jobs.push({ st, fn }); }
    /** Подробности участков: выполняются ПОСЛЕ создания зданий (когда известны двери и реальные размеры). */
    detail(fn) { this.details.push(fn); }

    /* ---------- реквизит ---------- */
    footprint(name, x, z, ry, s) {
      const d = Props.defs[name]; let x0 = -0.4, z0 = -0.4, x1 = 0.4, z1 = 0.4;
      if (d && d.boxes && d.boxes.length) { x0 = z0 = 1e9; x1 = z1 = -1e9; for (const b of d.boxes) { x0 = Math.min(x0, b[0]); z0 = Math.min(z0, b[2]); x1 = Math.max(x1, b[3]); z1 = Math.max(z1, b[5]); } }
      const c = Math.cos(ry), sn = Math.sin(ry); let ax = 1e9, az = 1e9, bx = -1e9, bz = -1e9;
      for (let i = 0; i < 4; i++) { const lx = (i & 1 ? x1 : x0) * s, lz = (i & 2 ? z1 : z0) * s, wx = lx * c + lz * sn, wz = -lx * sn + lz * c; ax = Math.min(ax, wx); bx = Math.max(bx, wx); az = Math.min(az, wz); bz = Math.max(bz, wz); }
      return [x + ax, z + az, x + bx, z + bz];
    }
    /** Поставить реквизит, если место свободно. o: {mask,s,v,col,y,force,flag}. Возвращает true при успехе. */
    put(name, x, z, ry, o) {
      o = o || {}; ry = ry || 0;
      const kp = PROP_KEEP[name];
      if (kp !== undefined && !o.force && keepRoll(x, z, name) >= kp) return true;   // «поставлено» (на деле прорежено) — чтобы tryPut не искал другое место
      const s = o.s || 1, fp = this.footprint(name, x, z, ry, s), mask = o.mask === undefined ? (OC.ROAD | OC.BLD | OC.PROP | OC.TREE | OC.FENCE | OC.KEEP) : o.mask;
      if (!o.force && !this.free(fp[0] + 0.05, fp[1] + 0.05, fp[2] - 0.05, fp[3] - 0.05, mask)) return false;
      if (!this.inside(x, z, 1)) return false;
      const d = Props.defs[name];
      this.mark(fp[0], fp[1], fp[2], fp[3], o.flag === undefined ? ((d && d.boxes && d.boxes.length) ? OC.PROP : 0) : o.flag);
      const oo = { s: o.s, v: o.v, col: o.col, y: o.y, dy: o.dy, rng: this.rng.fork(this.stats.props * 13 + 5), hp: o.hp, noCol: o.noCol };
      this._j(1, () => { const rec = Props.place(name, x, z, ry, oo); if (o.cb) o.cb(rec); });
      this.stats.props++;
      return true;
    }
    tree(name, x, z, s, o) {
      o = o || {};
      // Супер-густой лес: минимальный радиус коллизии
      if (!this.inside(x, z, 1.0) || !this.freeC(x, z, 0.28, OC.ROAD | OC.BLD | OC.PROP | OC.TREE | OC.FENCE | OC.WALK | OC.KEEP)) return false;
      this.markC(x, z, 0.32, OC.TREE);
      const ry = this.rng.range(0, TAU), tint = o.col;
      this._j(2, () => { Props.place(name, x, z, ry, { s, col: tint, rng: this.rng.fork(this.stats.trees + 3) }); });
      this.stats.trees++;
      return true;
    }
    /** Забор по оси: от (ax,az) до (bx,bz), сегменты 2.5 м. o: {gaps:[[t0,t1]], skip:вероятность пропуска, rng, pillars}. */
    fence(type, ax, az, bx, bz, o) {
      o = o || {};
      const L = Math.hypot(bx - ax, bz - az), n = Math.max(1, Math.round(L / 2.5)), dx = (bx - ax) / L, dz = (bz - az) / L, step = L / n, ry = Math.abs(dx) > 0.5 ? 0 : Math.PI / 2, rng = o.rng || this.rng;
      let placed = 0;
      for (let i = 0; i < n; i++) {
        const t0 = i * step, t1 = t0 + step, cx = ax + dx * (t0 + step / 2), cz = az + dz * (t0 + step / 2);
        let gap = false; if (o.gaps) for (const g of o.gaps) if (t1 > g[0] + 0.01 && t0 < g[1] - 0.01) gap = true;
        if (gap || (o.skip && rng.next() < o.skip)) continue;
        if (!this.inside(cx, cz, 1)) continue;
        const fp = this.footprint(type, cx, cz, ry, 1);
        if (!this.free(fp[0] + 0.05, fp[1] + 0.05, fp[2] - 0.05, fp[3] - 0.05, OC.ROAD | OC.BLD | OC.PROP | OC.TREE | OC.FENCE | OC.WALK | OC.KEEP)) continue;
        this.mark(fp[0], fp[1], fp[2], fp[3], OC.FENCE);
        const oo = { rng: this.rng.fork(this.stats.fences * 7 + 1), col: o.col, hp: o.hp };
        this._j(1, () => Props.place(type, cx, cz, ry, oo));
        this.stats.fences++; placed++;
      }
      return placed;
    }

    /* ---------- рисование земли (мировые координаты; слои: 0 основа, 1 дворы, 2 отмостки, 3 дороги, 4 разметка, 5 воронки, 6 прочее) ---------- */
    paint(layer, fn) { this.paintOps.push({ layer, fn, i: this.paintOps.length }); }

    /* ---------- якоря геймплея ---------- */
    later(fn) { this.jobs.push({ st: 5, fn }); }
    spawn(team, x, z, yaw) { this.spawns[team].push({ x, z, yaw }); }
    base(team, name, x, z, r) {
      const b = { team, name, x, z, r: r || 24 };
      this.bases[team] = b;
      this.landmark(name, x, z, team === 0 ? 'base0' : 'base1');
      return b;
    }
    cap(id, x, z, r, name) { this.caps.push({ id, x, z, r: r || 8, name: name || (t('Сектор ') + id) }); }
    /** Гарантированно размещает точку захвата: площадка полного радиуса, расширение радиуса поиска и ориентир на карте. */
    ensureCap(id, x, z, r, name) {
      r = r || 9;
      // BUG02: зона r должна быть свободна целиком, а не только в радиусе 4.5 м.
      const clear = (px, pz) => {
        for (const c of this.caps) if (Math.hypot(c.x - px, c.z - pz) < c.r + r) return false;
        for (const c of this.craters) if (Math.hypot(c.x - px, c.z - pz) < c.r + r) return false;
        return true;
      };
      const opt = { mask: OC.BLD | OC.FENCE | OC.PROP | OC.TREE, check: clear };
      let p = this.openSpot(x, z, r, 22, opt)
        || this.openSpot(x, z, r, 34, opt)
        || this.openSpot(x, z, r, 48, opt)
        || this.openSpot(x, z, r, 72, opt);
      if (!p) {
        // Полный радиус нигде не вписался: предупреждаем, а не ставим точку молча.
        console.warn('Maps.ensureCap: нет площадки ' + r + ' м для ' + id + ' «' + name + '» у (' + x + ',' + z + ')');
        p = { x, z };
      }
      this.cap(id, p.x, p.z, r, name);
      this.landmark(name || (t('Сектор ') + id), p.x, p.z, 'sector');
      return p;
    }
    landmark(name, x, z, kind) { this.landmarks.push({ name, x, z, kind: kind || 'zone' }); }
    /** Спавны команды в зоне zone=[x0,z0,x1,z1]: свободные места, не ближе minD друг к другу (после наполнения мира). */
    autoSpawns(team, zone, n, minD, yaw) {
      const rg = this.rng.fork(100 + team), out = this.spawns[team];
      for (let t = 0; t < n * 80 && out.length < n; t++) {
        const x = rg.range(zone[0], zone[2]), z = rg.range(zone[1], zone[3]);
        if (!this.freeC(x, z, 1.5, OC.BLD | OC.FENCE | OC.PROP | OC.TREE)) continue;
        const gy = World.groundY(x, z); if (World.circleBlocked(x, z, 1.0, gy + 0.3, gy + 2.2)) continue;
        let ok = true; for (const o of out) if (Math.hypot(o.x - x, o.z - z) < minD) { ok = false; break; }
        if (ok) out.push({ x, z, yaw });
      }
      // BUG02: догружаем до n, а не до 4. Сначала отдельный retry с исходным
      // minD, и только после него — проходы с постепенным ослаблением дистанции.
      for (const md of [minD, minD * 0.7, minD * 0.45, minD * 0.25]) {
        for (let t = 0; t < n * 120 && out.length < n; t++) {
          const x = rg.range(zone[0], zone[2]), z = rg.range(zone[1], zone[3]);
          if (!this.freeC(x, z, 0.8, OC.BLD)) continue;
          const gy = World.groundY(x, z); if (World.circleBlocked(x, z, 0.65, gy + 0.3, gy + 2.0)) continue;
          let ok = true; for (const o of out) if (Math.hypot(o.x - x, o.z - z) < md) { ok = false; break; }
          if (ok) out.push({ x, z, yaw });
        }
        if (out.length >= n) break;
      }
      // Последний рубеж: регулярная сетка по зоне, каждая ячейка ищет свободное место рядом.
      if (out.length < n) {
        const sx = zone[2] - zone[0], sz = zone[3] - zone[1];
        const cols = Math.max(1, Math.ceil(Math.sqrt(n * sx / sz))), rows = Math.ceil(n / cols);
        for (let k = 0; k < cols * rows && out.length < n; k++) {
          const cx = zone[0] + sx * ((k % cols) + 0.5) / cols, cz = zone[1] + sz * (Math.floor(k / cols) + 0.5) / rows;
          const q = this.openSpot(cx, cz, 0.8, 12, {}) || { x: cx, z: cz };
          const x = Math.min(zone[2] - 0.5, Math.max(zone[0] + 0.5, q.x));
          const z = Math.min(zone[3] - 0.5, Math.max(zone[1] + 0.5, q.z));
          let ok = true; for (const o of out) if (Math.hypot(o.x - x, o.z - z) < minD * 0.2) { ok = false; break; }
          if (ok) out.push({ x, z, yaw });
        }
      }
      // Если зона почти полностью застроена — добираем n уникальными точками сетки без проверок.
      if (out.length < n) {
        const sx = zone[2] - zone[0], sz = zone[3] - zone[1], cols = 6, rows = Math.ceil(n / cols);
        for (let k = out.length; k < n; k++) {
          const x = zone[0] + sx * ((k % cols) + 0.5) / cols, z = zone[1] + sz * (Math.floor(k / cols) + 0.5) / rows;
          out.push({ x, z, yaw });
        }
      }
      if (out.length === 0) {
        const cx = (zone[0] + zone[2]) * 0.5, cz = (zone[1] + zone[3]) * 0.5;
        const p = this.openSpot(cx, cz, 1.0, 40, {}) || { x: cx, z: cz };
        out.push({ x: p.x, z: p.z, yaw });
      }
    }
    /** Подборы (патроны/аптечки/гранаты): внутри зданий и на улице. */
    autoPickups(n) {
      const rg = this.rng.fork(200), bl = Buildings.list; let tries = 0;
      while (this.pickups.length < n && tries++ < n * 60) {
        const type = rg.pick(['ammo', 'ammo', 'med', 'nade', 'ammo', 'med']);
        if (bl.length && rg.chance(0.62)) {
          const b = rg.pick(bl), k = (rg.chance(0.7) || b.N < 2) ? 0 : rg.int(0, Math.min(b.N - 1, 2)), rooms = b.rooms[k];
          if (!rooms || !rooms.length) continue;
          const r = rg.pick(rooms); if (r.type === 'core') continue;
          for (let a = 0; a < 6; a++) {
            const x = b.x0 + r.x + rg.range(0.6, Math.max(0.7, r.w - 0.6)), z = b.z0 + r.z + rg.range(0.6, Math.max(0.7, r.d - 0.6)), y = b.ft(k);
            if (!World.circleBlocked(x, z, 0.4, y + 0.2, y + 1.5)) { this.pickups.push({ type, x, y, z, ind: true }); break; }
          }
        } else {
          const x = rg.range(this.x0 + 28, this.x1 - 28), z = rg.range(this.z0 + 28, this.z1 - 28);
          if (!this.freeC(x, z, 1, OC.BLD | OC.FENCE | OC.PROP | OC.TREE)) continue;
          const y = World.groundY(x, z); if (World.circleBlocked(x, z, 0.5, y + 0.3, y + 1.6)) continue;
          this.pickups.push({ type, x, y, z, ind: false });
        }
      }
    }
    /** Ищет свободное открытое место (радиус r) около (x,z) по спирали; проверка по реальным коллайдерам мира. */
    openSpot(x, z, r, maxR, opt) {
      opt = opt || {};
      for (let q = 0; q < 160; q++) {
        const a = q * 2.399, d = Math.sqrt(q / 160) * maxR, px = x + Math.cos(a) * d, pz = z + Math.sin(a) * d;
        if (!this.inside(px, pz, r + 2)) continue;
        if (opt.mask && !this.freeC(px, pz, r, opt.mask)) continue;
        if (opt.check && !opt.check(px, pz)) continue;
        const gy = World.groundY(px, pz);
        if (World.circleBlocked(px, pz, r, gy + 0.35, gy + 2.2)) continue;
        if (opt.roadOnly && !(this.occAt(px, pz) & OC.ROAD)) continue;
        return { x: px, z: pz, y: gy };
      }
      return null;
    }
  }

  /* ------------------------------------------------------------
     Роспись дорог
     ------------------------------------------------------------ */
  function paintRoad(ctx, g, r, phase) {
    const ax = r.axis === 'x', c = r.c, w = r.w, rg = new Rng(((c * 131 + r.a0 * 7 + (ax ? 1 : 2)) | 0) >>> 0), pal = ctx.def.palette;
    const P = (u, v) => ax ? [u, c + v] : [c + v, u];
    const R = (u0, v0, u1, v1) => { const a = P(u0, v0), b = P(u1, v1); g.fillRect(Math.min(a[0], b[0]), Math.min(a[1], b[1]), Math.abs(b[0] - a[0]), Math.abs(b[1] - a[1])); };
    const L = (u0, v0, u1, v1, lw) => { const a = P(u0, v0), b = P(u1, v1); g.lineWidth = lw; g.beginPath(); g.moveTo(a[0], a[1]); g.lineTo(b[0], b[1]); g.stroke(); };
    const inX = u => { for (const o of ctx.roads) if (o.axis !== r.axis && Math.abs(u - o.c) < o.w / 2 + o.walk + 0.6) return true; return false; };
    const len = r.a1 - r.a0;
    if (r.kind === 'asphalt') {
      if (phase === 0) {
        g.fillStyle = rgba(pal.dirtRoad, 0.5); R(r.a0, -w / 2 - r.walk - 1.1, r.a1, w / 2 + r.walk + 1.1);
        if (r.walk) for (const s of [-1, 1]) {
          const a = w / 2, b = w / 2 + r.walk;
          g.fillStyle = hexs(pal.walk || 0x8d8b84); R(r.a0, s < 0 ? -b : a, r.a1, s < 0 ? -a : b);
          g.fillStyle = 'rgba(60,58,54,0.7)'; R(r.a0, s < 0 ? -a - 0.18 : a, r.a1, s < 0 ? -a : a + 0.18);
          g.strokeStyle = 'rgba(70,68,62,0.35)';
          for (let u = r.a0; u < r.a1; u += 1.5) L(u, s < 0 ? -b : a, u, s < 0 ? -a : b, 0.03);
          g.fillStyle = 'rgba(54,50,44,0.35)';
          for (let i = 0; i < len / 5; i++) { const u = rg.range(r.a0, r.a1), v = (s < 0 ? -1 : 1) * rg.range(a + 0.3, b - 0.3); R(u, v, u + rg.range(0.3, 1.2), v + rg.range(0.2, 0.7)); }
        }
        return;
      }
      g.fillStyle = hexs(pal.asphalt); R(r.a0, -w / 2, r.a1, w / 2);
      for (let u = r.a0; u < r.a1; u += rg.range(3, 7)) {            // ремонтные заплатки и пятна
        const k = rg.range(0.8, 1.2), cc = rgbOf(pal.asphalt); g.fillStyle = 'rgba(' + (cc[0] * k | 0) + ',' + (cc[1] * k | 0) + ',' + (cc[2] * k | 0) + ',0.5)';
        const v0 = rg.range(-w / 2, w / 2 - 0.8); R(u, v0, u + rg.range(1, 4.5), v0 + rg.range(0.6, 2.6));
      }
      g.strokeStyle = 'rgba(18,18,18,0.5)';
      for (let i = 0; i < len / 4; i++) {                              // трещины
        let u = rg.range(r.a0, r.a1), v = rg.range(-w / 2, w / 2);
        for (let s = 0; s < 4; s++) { const nu = u + rg.range(-1.5, 1.5), nv = clamp(v + rg.range(-0.9, 0.9), -w / 2, w / 2); L(u, v, nu, nv, 0.05); u = nu; v = nv; }
      }
      if (r.lines) {
        g.strokeStyle = 'rgba(230,226,210,0.8)';
        for (const s of [-1, 1]) for (let u = r.a0; u < r.a1; u += 6) if (rg.next() > 0.12 && !inX(u + 3)) L(u, s * (w / 2 - 0.45), u + 6, s * (w / 2 - 0.45), 0.14);
        g.strokeStyle = 'rgba(226,216,170,0.85)';
        for (let u = r.a0; u < r.a1; u += 7) if (rg.next() > 0.1 && !inX(u + 1.7)) L(u, 0, u + 3.4, 0, 0.16);
      }
    } else {
      g.fillStyle = rgba(pal.dirtRoad, 0.42); R(r.a0, -w / 2 - 1.3, r.a1, w / 2 + 1.3);
      g.fillStyle = hexs(pal.dirtRoad); R(r.a0, -w / 2, r.a1, w / 2);
      for (let i = 0; i < len / 3; i++) {                              // пятна
        const u = rg.range(r.a0, r.a1), v = rg.range(-w / 2, w / 2), k = rg.range(0.7, 1.25), cc = rgbOf(pal.dirtRoad);
        g.fillStyle = 'rgba(' + (cc[0] * k | 0) + ',' + (cc[1] * k | 0) + ',' + (cc[2] * k | 0) + ',0.35)'; const a = P(u, v); g.beginPath(); g.ellipse(a[0], a[1], rg.range(0.6, 2.4), rg.range(0.4, 1.1), ax ? 0 : Math.PI / 2, 0, TAU); g.fill();
      }
      for (const off of [-w * 0.2, w * 0.2]) {                         // колеи
        g.strokeStyle = 'rgba(52,40,28,0.5)'; g.lineWidth = 0.34; g.beginPath(); let v = off;
        for (let u = r.a0; u <= r.a1; u += 2) { v = off + Math.sin(u * 0.07 + off) * 0.25 + rg.range(-0.05, 0.05); const a = P(u, v); if (u === r.a0) g.moveTo(a[0], a[1]); else g.lineTo(a[0], a[1]); }
        g.stroke();
      }
      g.strokeStyle = 'rgba(86,104,56,0.5)'; g.lineWidth = 0.5;           // трава посередине
      for (let u = r.a0; u < r.a1; u += 5) if (rg.next() > 0.3) L(u, 0, u + rg.range(1.5, 4.5), 0, 0.5);
      for (let i = 0; i < len / 22; i++) { const u = rg.range(r.a0, r.a1), v = rg.range(-w / 2 + 0.4, w / 2 - 0.4), a = P(u, v); g.fillStyle = 'rgba(52,60,66,0.42)'; g.beginPath(); g.ellipse(a[0], a[1], rg.range(0.8, 1.9), rg.range(0.5, 1.1), ax ? 0 : Math.PI / 2, 0, TAU); g.fill(); }
    }
  }
  /** Пешеходные переходы на подходах к перекрёсткам. */
  function paintZebra(ctx, g, r) {
    const ax = r.axis === 'x';
    for (const o of ctx.roads) if (o.axis !== r.axis && o.c > r.a0 && o.c < r.a1) for (const s of [-1, 1]) {
      const u = o.c + s * (o.w / 2 + o.walk / 2);
      g.fillStyle = 'rgba(232,230,220,0.82)';
      for (let v = -r.w / 2 + 0.5; v < r.w / 2 - 0.4; v += 1.0) { if (ax) g.fillRect(u - 1.4, r.c + v, 2.8, 0.5); else g.fillRect(r.c + v, u - 1.4, 0.5, 2.8); }
    }
  }

  /* ------------------------------------------------------------
     Основа земли: шумовая подложка + пятна
     ------------------------------------------------------------ */
  function paintBase(ctx, g) {
    const N = 256, c = Tex.canvas(N), cg = c.getContext('2d'), im = cg.createImageData(N, N), d = im.data, pal = ctx.def.palette, s = ctx.hseed;
    const A = rgbOf(pal.grassD), B = rgbOf(pal.grassL), D = rgbOf(pal.dirt), Dr = rgbOf(pal.dry);
    for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) {
      const wx = ctx.x0 + x / N * ctx.W, wz = ctx.z0 + y / N * ctx.W;
      const n = fbm(wx * 0.045, wz * 0.045, 4, s), dry = smoothstep(0.5, 0.72, fbm(wx * 0.02 + 40, wz * 0.02 - 11, 3, s + 5)), dirt = smoothstep(0.6, 0.78, fbm(wx * 0.034 - 20, wz * 0.034 + 8, 3, s + 9));
      let col = mix3(A, B, n); col = mix3(col, Dr, dry * pal.dryK); col = mix3(col, D, dirt * pal.dirtK);
      const o = (y * N + x) * 4; d[o] = col[0]; d[o + 1] = col[1]; d[o + 2] = col[2]; d[o + 3] = 255;
    }
    cg.putImageData(im, 0, 0);
    g.imageSmoothingEnabled = true; g.drawImage(c, ctx.x0, ctx.z0, ctx.W, ctx.W);
    const rg = new Rng(ctx.seed ^ 0xabc);                                  // мелкие пятна травы/земли
    for (let i = 0; i < ctx.W * 5; i++) {
      const x = rg.range(ctx.x0, ctx.x1), z = rg.range(ctx.z0, ctx.z1), k = rg.range(0.82, 1.18), cc = mix3(A, B, rg.next());
      g.fillStyle = 'rgba(' + (cc[0] * k | 0) + ',' + (cc[1] * k | 0) + ',' + (cc[2] * k | 0) + ',0.38)';
      g.beginPath(); g.ellipse(x, z, rg.range(0.5, 2.6), rg.range(0.4, 1.8), rg.range(0, 3), 0, TAU); g.fill();
    }
  }

  /* ------------------------------------------------------------
     Трава: пучки из трёх пересекающихся квадов, инстансинг по чанкам 40 м, видимость по дальности
     ------------------------------------------------------------ */
  function grassGeometry() {
    if (grassGeo) return grassGeo;
    const pos = [], uv = [], col = [], nor = [], idx = [], W = 0.46, Hh = 0.3;
    for (let q = 0; q < 3; q++) {
      const a = q * Math.PI / 3, cx = Math.cos(a) * W / 2, cz = Math.sin(a) * W / 2, o = pos.length / 3;
      pos.push(-cx, 0, -cz, cx, 0, cz, cx, Hh, cz, -cx, Hh, -cz); uv.push(0, 0, 1, 0, 1, 1, 0, 1);
      col.push(0.62, 0.62, 0.62, 0.62, 0.62, 0.62, 1, 1, 1, 1, 1, 1); nor.push(0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0);
      idx.push(o, o + 1, o + 2, o, o + 2, o + 3);
    }
    const g = new THREE.BufferGeometry();
    g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute('normal', new THREE.Float32BufferAttribute(nor, 3));
    g.setAttribute('uv', new THREE.Float32BufferAttribute(uv, 2)); g.setAttribute('color', new THREE.Float32BufferAttribute(col, 3)); g.setIndex(idx);
    g.computeBoundingSphere(); grassGeo = g; return g;
  }
  function grassMaterial() {
    if (grassMat) return grassMat;
    const m = new THREE.MeshLambertMaterial({ map: Tex.get('grass'), alphaTest: 0.5, side: THREE.DoubleSide, vertexColors: true });
    m.onBeforeCompile = sh => {
      sh.uniforms.uWT = Maps.windU;
      sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\nuniform float uWT;')
        .replace('#include <lights_lambert_vertex>', '#include <lights_lambert_vertex>\n#ifdef DOUBLE_SIDED\nvLightBack = vLightFront; vIndirectBack = vIndirectFront;\n#endif')
        .replace('#include <begin_vertex>', '#include <begin_vertex>\n#ifdef USE_INSTANCING\nfloat sw = sin(uWT * 1.8 + instanceMatrix[3].x * 0.7 + instanceMatrix[3].z * 0.5) * 0.09 * position.y; transformed.x += sw; transformed.z += sw * 0.6;\n#endif');
    };
    grassMat = m; return m;
  }

  /* ------------------------------------------------------------
     Валидация: достижимость спавнов/точек на сетке 2 м (внешние пространства)
     ------------------------------------------------------------ */
  function reachable(ctx, pts) {
    const S = 2, n = Math.floor(ctx.W / S), st = new Uint8Array(n * n);   // 0 неизвестно, 1 проходимо, 2 нет
    const ok = (i, j) => {
      if (i < 0 || j < 0 || i >= n || j >= n) return false;
      const k = j * n + i; if (st[k]) return st[k] === 1;
      const x = ctx.x0 + (i + 0.5) * S, z = ctx.z0 + (j + 0.5) * S, gy = World.groundY(x, z);
      const b = World.circleBlocked(x, z, 0.5, gy + 0.35, gy + 1.8); st[k] = b ? 2 : 1; return !b;
    };
    const cellOf = p => [Math.floor((p.x - ctx.x0) / S), Math.floor((p.z - ctx.z0) / S)];
    let start = null; for (const p of pts) { const c = cellOf(p); if (ok(c[0], c[1])) { start = c; break; } }
    if (!start) return { ok: false, why: 'нет проходимой стартовой клетки', frac: 0 };
    const seen = new Uint8Array(n * n), qu = new Int32Array(n * n); let h = 0, t = 0; qu[t++] = start[1] * n + start[0]; seen[qu[0]] = 1;
    let walk = 0; for (let k = 0; k < n * n; k++) { const i = k % n, j = (k / n) | 0; if (ok(i, j)) walk++; }
    while (h < t) {
      const k = qu[h++], i = k % n, j = (k / n) | 0;
      for (let d = 0; d < 8; d++) {
        const a = i + (d === 0 || d === 4 || d === 5 ? 1 : d === 1 || d === 6 || d === 7 ? -1 : 0), b = j + (d === 2 || d === 4 || d === 6 ? 1 : d === 3 || d === 5 || d === 7 ? -1 : 0);
        if (a < 0 || b < 0 || a >= n || b >= n) continue; const kk = b * n + a; if (seen[kk] || !ok(a, b)) continue;
        if (d >= 4 && (!ok(i, b) || !ok(a, j))) continue;
        seen[kk] = 1; qu[t++] = kk;
      }
    }
    const miss = [];
    for (const p of pts) { const c = cellOf(p); let hit = false; for (let di = -1; di <= 1 && !hit; di++) for (let dj = -1; dj <= 1; dj++) { const a = c[0] + di, b = c[1] + dj; if (a >= 0 && b >= 0 && a < n && b < n && seen[b * n + a]) { hit = true; break; } } if (!hit) miss.push(p); }
    return { ok: miss.length === 0, miss, frac: walk ? t / walk : 0, walk, reach: t };
  }

  /* ------------------------------------------------------------
     Минимап (вид сверху, векторный)
     ------------------------------------------------------------ */
  function paintMini(ctx) {
    const S = 384, c = Tex.canvas(S), g = c.getContext('2d'), k = S / ctx.W, pal = ctx.def.palette;
    g.setTransform(k, 0, 0, k, -ctx.x0 * k, -ctx.z0 * k);
    g.fillStyle = hexs(pal.mini || pal.grassD); g.fillRect(ctx.x0, ctx.z0, ctx.W, ctx.W);
    g.fillStyle = 'rgba(30,50,28,0.55)'; const m = 22;                     // лесной пояс
    g.fillRect(ctx.x0, ctx.z0, ctx.W, m); g.fillRect(ctx.x0, ctx.z1 - m, ctx.W, m); g.fillRect(ctx.x0, ctx.z0, m, ctx.W); g.fillRect(ctx.x1 - m, ctx.z0, m, ctx.W);
    for (const r of ctx.rects) if (r.t === 'road') {
      const [a, b, c2, d] = r.r;
      if (r.walk) { g.fillStyle = '#9a978d'; const e = r.walk; if (r.axis === 'x') g.fillRect(a, b - e, c2 - a, d - b + 2 * e); else g.fillRect(a - e, b, c2 - a + 2 * e, d - b); }
      g.fillStyle = r.k === 'asphalt' ? '#5d5f62' : '#8a7a5c'; g.fillRect(a, b, c2 - a, d - b);
    }
    for (const r of ctx.rects) if (r.t === 'bld') { const [a, b, c2, d] = r.r; g.fillStyle = r.h >= 5 ? '#3a3d42' : '#4a4d52'; g.fillRect(a, b, c2 - a, d - b); g.strokeStyle = 'rgba(0,0,0,0.5)'; g.lineWidth = 0.4; g.strokeRect(a, b, c2 - a, d - b); }
    for (const r of ctx.rects) if (r.t === 'fence') { g.strokeStyle = 'rgba(210,200,170,0.4)'; g.lineWidth = 0.3; g.beginPath(); g.moveTo(r.a[0], r.a[1]); g.lineTo(r.b[0], r.b[1]); g.stroke(); }
    return c;
  }

  /* ------------------------------------------------------------
     Генерация
     ------------------------------------------------------------ */
  function stage(ctx, st) { const out = []; for (const j of ctx.jobs) if (j.st === st) out.push(j); return out; }
  async function runJobs(list, prog, p0, p1, label) {
    let last = performance.now();
    for (let i = 0; i < list.length; i++) {
      list[i].fn();
      const now = performance.now();
      if (now - last > 24) { prog(p0 + (p1 - p0) * (i + 1) / list.length, label); await nextTick(); last = performance.now(); }
    }
    prog(p1, label);
  }

  async function build(def, seed, prog) {
    const ctx = new MapCtx(def, seed), t0 = performance.now(), T = {};
    prog(0.02, t('Планировка')); await nextTick();
    def.plan(ctx); T.plan = performance.now() - t0;
    // ---- рельеф ----
    prog(0.08, t('Рельеф')); await nextTick();
    World.init(ctx.x0, ctx.z0, ctx.x1, ctx.z1);
    World.initTerrain((x, z) => ctx.height(x, z));
    World.groundMat = (x, z) => ctx.matAt(x, z);
    const grp = new THREE.Group(); grp.name = 'map'; G.scene.add(grp); ctx.group = grp;
    T.terrain = performance.now() - t0;
    // ---- здания (до росписи: нужны двери и реальные размеры) ----
    await runJobs(stage(ctx, 0), prog, 0.12, 0.4, t('Здания'));
    T.bld = performance.now() - t0;
    ctx.tpls.forEach(t => { t.tpl = null; }); ctx.tpls.clear();       // шаблоны клонирования больше не нужны — освобождаем память
    prog(0.4, t('Участки и дворы')); await nextTick();
    for (let i = 0; i < ctx.details.length; i++) { ctx.details[i](); if ((i & 15) === 15) await nextTick(); }
    // ---- текстура земли ----
    prog(0.44, t('Текстура земли')); await nextTick();
    const S = Q.level === 'low' ? 1024 : Q.level === 'high' ? 3072 : 2048, gc = Tex.canvas(S), g = gc.getContext('2d'), k = S / ctx.W;
    g.setTransform(k, 0, 0, k, -ctx.x0 * k, -ctx.z0 * k);
    paintBase(ctx, g);
    ctx.paintOps.sort((a, b) => a.layer - b.layer || a.i - b.i);
    let last = performance.now();
    for (let i = 0; i < ctx.paintOps.length; i++) { g.save(); ctx.paintOps[i].fn(g); g.restore(); if (performance.now() - last > 30) { prog(0.44 + 0.12 * i / ctx.paintOps.length, t('Текстура земли')); await nextTick(); last = performance.now(); } }
    const gtex = Tex.fromCanvas(gc, true, false); gtex.anisotropy = 8;   // косые углы земли без «мыла»/пикселей, кап по железу делает THREE
    ctx.groundTex = gtex; ctx.terrain = worldBuildTerrain(grp, gtex, Tex.get('gdet'));
    // «юбка» за краем карты: тот же цвет, чтобы не было пустоты за границей
    const shp = new THREE.Shape(), E = 1600, hole = new THREE.Path();
    shp.moveTo(-E, -E); shp.lineTo(E, -E); shp.lineTo(E, E); shp.lineTo(-E, E); shp.lineTo(-E, -E);
    hole.moveTo(ctx.x0 + 0.4, ctx.z0 + 0.4); hole.lineTo(ctx.x0 + 0.4, ctx.z1 - 0.4); hole.lineTo(ctx.x1 - 0.4, ctx.z1 - 0.4); hole.lineTo(ctx.x1 - 0.4, ctx.z0 + 0.4); hole.lineTo(ctx.x0 + 0.4, ctx.z0 + 0.4);
    shp.holes.push(hole);
    const sg = new THREE.ShapeGeometry(shp); sg.rotateX(Math.PI / 2);
    const sk = new THREE.Mesh(sg, new THREE.MeshLambertMaterial({ color: lin(def.palette.skirt) }));
    sk.position.y = -0.04; sk.frustumCulled = false; sk.renderOrder = -5; grp.add(sk); ctx.skirt = sk;
    T.paint = performance.now() - t0;
    await runJobs(stage(ctx, 1), prog, 0.58, 0.72, t('Реквизит'));
    await runJobs(stage(ctx, 2), prog, 0.72, 0.8, t('Растительность'));
    T.props = performance.now() - t0;
    // ---- трава ----
    prog(0.82, t('Трава')); await nextTick();
    buildGrass(ctx, grp);
    prog(0.86, t('Сборка геометрии')); await nextTick();
    Props.buildAll(grp);
    T.grass = performance.now() - t0;
    // ---- якоря ----
    prog(0.9, t('Точки появления')); await nextTick();
    ctx.live = true;
    await runJobs(stage(ctx, 5), prog, 0.9, 0.95, t('Точки появления'));
    // Пропы стадии 5 получают коллайдеры сразу, а меши — только при flush.
    // Без повторного вызова баррикады у перекрёстка невидимы, но блокируют.
    if (Batch.live) Batch.flush();
    if (!ctx.bmps) ctx.bmps = [[], []]; if (!ctx.spawns) ctx.spawns = [[], []]; if (!ctx.caps) ctx.caps = [];
    const pts = (ctx.spawns[0] || []).concat(ctx.spawns[1] || [], ctx.caps || [], (ctx.bmps[0] || []), (ctx.bmps[1] || []));
    const needCaps = def.caps || 3;
    if (!ctx.spawns[0].length || !ctx.spawns[1].length || ctx.caps.length !== needCaps) { const e = new Error('Валидация карты: требуется 2 базы и ' + needCaps + ' точек захвата'); e.retry = true; e.ctx = ctx; throw e; }
    // BUG02: в тексте обещаны 2 базы, а проверялись только спавны и точки захвата.
    if (!ctx.bases[0] || !ctx.bases[1]) { const e = new Error('Валидация карты: требуется 2 базы'); e.retry = true; e.ctx = ctx; throw e; }
    // BUG02: старый fallback доводил команду лишь до 4 спавнов, а валидация проверяла только >0.
    const needSpawns = 18;
    if (ctx.spawns[0].length < needSpawns || ctx.spawns[1].length < needSpawns) {
      const e = new Error('Валидация карты: спавнов ' + ctx.spawns[0].length + '/' + ctx.spawns[1].length + ', требуется ' + needSpawns + ' на команду');
      e.retry = true; e.ctx = ctx; throw e;
    }
    const rr = reachable(ctx, pts);
    ctx.valid = rr; T.valid = performance.now() - t0;
    if (!rr.ok) { const e = new Error('Валидация карты: недостижимы точки ' + (rr.miss ? rr.miss.length : '?') + ' (' + (rr.why || '') + ')'); e.retry = true; e.ctx = ctx; throw e; }
    if (rr.frac < (def.minReach || 0.6)) { const e = new Error('Валидация карты: связность ' + rr.frac.toFixed(2)); e.retry = true; e.ctx = ctx; throw e; }
    ctx.mini = paintMini(ctx);
    ctx.timings = T; T.total = performance.now() - t0;
    return ctx;
  }

  function buildGrass(ctx, grp) {
    const dens = (ctx.def.grassK === undefined ? 1 : ctx.def.grassK) * Q.grass * 0.75;
    if (dens <= 0.01) { ctx.grass = null; return; }
    const set = new InstSet(grassGeometry(), grassMaterial(), { chunk: 40, cast: false, recv: true }), rg = new Rng(ctx.seed ^ 0x6a55), W = ctx.W;
    const col = [0x6f8f45, 0x7d9b4a, 0x5f8040, 0x8a9a4a, 0x93a055, 0x6a7f3c], dry = [0x8c8a52, 0x9a8f58];
    let n = 0;
    for (let j = 1; j < W - 1; j++) for (let i = 1; i < W - 1; i++) {
      const k = j * W + i, o = ctx.occ[k];
      if (o & (OC.ROAD | OC.BLD | OC.WALK | OC.PROP | OC.FENCE | OC.TREE)) continue;
      if (ctx.mat[k] !== MT.GRASS) continue;
      const wx = ctx.x0 + i, wz = ctx.z0 + j, patch = fbm(wx * 0.06, wz * 0.06, 2, ctx.hseed + 3);
      let cnt = dens * (0.24 + Math.max(0, patch - 0.3) * 2.2) * (o & OC.LOT ? 0.8 : 1.1); let c = Math.floor(cnt); if (rg.next() < cnt - c) c++;
      for (let q = 0; q < c; q++) {
        const x = wx + rg.next(), z = wz + rg.next(), s = rg.range(0.6, 1.0), isDry = rg.next() < (ctx.def.dryGrass || 0.15);
        set.add(x, World.groundY(x, z) - 0.02, z, rg.range(0, TAU), s, rg.range(0.7, 1.15), s, isDry ? rg.pick(dry) : rg.pick(col)); n++;
      }
    }
    set.build(grp); ctx.grass = set; ctx.grassN = n;
  }

  /** Фабрика для карты: регистрация раскладки. def: {name, half, amp, baseMat, palette, plan(ctx), minReach}. */
  function reg(id, def) { def.id = id; defs[id] = def; }

  function unload() {
    if (!cur) return;
    const ctx = cur; cur = null;
    try {
      Props.clear(); Buildings.clear(); Batch.clear();
      if (ctx.grass) ctx.grass.dispose();
      if (ctx.terrain && ctx.terrain.userData.dispose) ctx.terrain.userData.dispose();
      if (ctx.groundTex) ctx.groundTex.dispose();
      if (ctx.skirt) { ctx.skirt.geometry.dispose(); ctx.skirt.material.dispose(); }
      if (ctx.group && ctx.group.parent) ctx.group.parent.remove(ctx.group);
    } catch (e) { console.warn('unload', e); }
  }

  /** Сгенерировать карту; при невалидном результате — повтор со смещённым seed (до 3 попыток). */
  async function generate(id, seed, onProgress) {
    GeoBuilder.segCut = Q.level === 'low' ? 2 : Q.level === 'medium' ? 1 : 0; Props.clearGeo && Props.clearGeo();
    const def = defs[id]; if (!def) throw new Error('Нет карты ' + id);
    const prog = onProgress || (() => { });
    unload(); Props.clear(); Buildings.clear(); Batch.clear();
    let ctx = null, err = null;
    for (let a = 0; a < 3; a++) {
      try { ctx = await build(def, (seed | 0) + a * 1013, prog); err = null; break; }
      catch (e) {
        err = e; console.warn('Карта: ' + e.message + ' — повтор ' + (a + 1));
        cur = e.ctx || cur; unload(); cur = null; Props.clear(); Buildings.clear(); Batch.clear();
        if (!e.retry) throw e;
      }
    }
    if (!ctx) throw err;
    cur = ctx;
    const gy = (x, z) => World.groundY(x, z);
    const map = {
      id, name: def.name, half: def.half, ctx, seed: ctx.seed, bounds: { x0: ctx.x0, z0: ctx.z0, x1: ctx.x1, z1: ctx.z1 }, mini: ctx.mini,
      spawns: ctx.spawns.map(l => l.map(p => ({ x: p.x, z: p.z, y: gy(p.x, p.z), yaw: p.yaw }))),
      bases: [0, 1].map(t => {
        const b = ctx.bases[t];
        if (b) return { team: t, name: b.name, x: b.x, z: b.z, y: gy(b.x, b.z), r: b.r || 24 };
        const sp = ctx.spawns[t];
        const cx = sp.length ? sp.reduce((s, p) => s + p.x, 0) / sp.length : (t === 0 ? -def.half + 45 : def.half - 45);
        const cz = sp.length ? sp.reduce((s, p) => s + p.z, 0) / sp.length : 0;
        return { team: t, name: t === 0 ? 'База СИНИХ' : 'База КРАСНЫХ', x: cx, z: cz, y: gy(cx, cz), r: 24 };
      }),
      caps: ctx.caps.map(c => ({ id: c.id, name: c.name || (t('Сектор ') + c.id), x: c.x, z: c.z, y: gy(c.x, c.z), r: c.r })),
      landmarks: ctx.landmarks.slice(),
      bmps: ctx.bmps.map(l => l.map(p => ({ x: p.x, z: p.z, y: gy(p.x, p.z), yaw: p.yaw }))),
      pickups: ctx.pickups, roads: ctx.roads, rects: ctx.rects, group: ctx.group, timings: ctx.timings, valid: ctx.valid
    };
    G.map = map; Maps.cur = map; G.landmarks = map.landmarks;
    return map;
  }

  /** Каждые ~0.4 с: видимость чанков травы по дальности и интерьеров зданий. */
  let visT = 0;
  function update(dt, cam) {
    Maps.windU.value = G.time;
    visT -= dt; if (visT > 0 || !cur) return; visT = 0.4;
    const R = Q.level === 'low' ? 16 : Q.level === 'medium' ? 24 : 34;
    if (cur.grass && cur.grass.group) cur.grass.groups.forEach(gr => {
      if (!gr.mesh) return; const c = gr.mesh.geometry.boundingSphere.center, rr = gr.mesh.geometry.boundingSphere.radius;
      gr.mesh.visible = Math.hypot(c.x - cam.x, c.z - cam.z) < R + rr;
    });
    Buildings.updateLOD(cam.x, cam.z, Q.level === 'low' ? 45 : 70);
  }

  return { defs, reg, generate, unload, update, OC, MapCtx, windU: { value: 0 }, cur: null, get ctx() { return cur; }, reachable };
})();

/* ===== 57_mapkit.js ===== */
/* ============================================================
   MapKit — общие заготовки раскладок карт: участок частного сектора (дом + двор + забор + калитка),
   лесной пояс, баррикады, блокпосты, опоры ЛЭП, обломки, площади. Вызывается из plan() карт.
   ============================================================ */
const MapKit = (() => {
  const WALLS = [0xe8e2d0, 0xd9d4a8, 0xbcd0b4, 0xb8cce0, 0xe6c8c0, 0xf0f0ea, 0xc9b79c, 0xd8c8a0];
  const ROOFS = [0x6e7274, 0x9c4c3a, 0x4f7455, 0x6a4a3a, 0x5a6e8a, 0x84705c];
  const OCm = () => Maps.OC;
  const HALF = Math.PI / 2;
  const posIn = (rng, r) => [rng.range(r[0], r[2]), rng.range(r[1], r[3])];
  const okR = r => r && r[2] - r[0] > 1 && r[3] - r[1] > 1;

  /** Попытки поставить реквизит случайно в прямоугольнике r. Возвращает true при успехе. */
  function tryPut(ctx, rng, name, r, tries, o) {
    if (!okR(r)) return false; o = o || {};
    for (let i = 0; i < tries; i++) {
      const p = posIn(rng, r), ry = o.ry !== undefined ? o.ry : rng.pick([0, HALF, Math.PI, -HALF]);
      if (ctx.put(name, p[0], p[1], ry, o)) return true;
    }
    return false;
  }

  /* ---------- частный участок: дом + двор + забор + калитка ---------- */
  /** Создаёт участок [x0,z0,x1,z1]; face 'S' — фасад у z0 (дорога с меньшей z), 'N' — у z1. o: {dm — разрушенность 0..1, two, kind}. */
  function lot(ctx, x0, z0, x1, z1, face, id, o) {
    o = o || {};
    const OC = OCm(), rng = ctx.rng.fork(id * 101 + 7), W = x1 - x0, D = z1 - z0, S = face === 'S', dm = o.dm || 0;
    const fz = S ? z0 : z1, bz = S ? z1 : z0;
    const two = o.two !== undefined ? o.two : rng.chance(0.4);
    const hw = two ? rng.pick([10, 11, 12]) : rng.pick([8, 9, 10, 11]), hd = two ? rng.pick([8, 9]) : rng.pick([7, 8]);
    const sb = rng.int(5, Math.max(5, Math.min(8, Math.floor((D - hd - 5) / 2))));
    const hx0 = Math.round(x0 + rng.range(3, Math.max(3.1, W - hw - 3))), hz0 = S ? Math.round(z0 + sb) : Math.round(z1 - sb - hd);
    const ruin = clamp(Math.floor(dm * 4 + rng.range(-0.7, 0.5)), 0, 3);
    const brick = rng.chance(0.28);
    const style = { wall: brick ? 'brick' : 'plaster', wallCol: brick ? rng.pick([0xffffff, 0xf0e2d4, 0xe6d2c0]) : rng.pick(WALLS), roof: 'gable', roofCol: rng.pick(ROOFS) };
    const plan = ctx.building({ kind: two ? 'house2' : 'house1', x0: hx0, z0: hz0, w: hw, d: hd, floors: two ? 2 : 1, style, ruin, face, doorI: rng.int(2, hw - 3), furn: o.furn });
    ctx.mark(x0, z0, x1, z1, OC.LOT);
    // воронка во дворе (рельеф меняется на этапе плана)
    if (dm > 0.3 && rng.chance(dm * 0.8)) {
      const bx = [x0 + 4, S ? hz0 + hd + 3 : z0 + 3, x1 - 4, S ? z1 - 3 : hz0 - 3];
      if (okR(bx)) { const p = posIn(rng, bx); if (!(p[0] > hx0 - 3 && p[0] < hx0 + hw + 3 && p[1] > hz0 - 3 && p[1] < hz0 + hd + 3)) ctx.crater(p[0], p[1], rng.range(1.8, 3.4)); }
    }
    const L = { x0, z0, x1, z1, W, D, S, fz, bz, rng, dm, plan, hx0, hz0, hw, hd, ftype: o.ftype || rng.pick(['fenceWood', 'fenceWood', 'fenceMetal', 'fenceChain']), orchard: o.orchard };
    ctx.detail(() => yard(ctx, L));
    return plan;
  }

  function yard(ctx, L) {
    const OC = OCm(), { x0, z0, x1, z1, W, S, fz, bz, rng, dm, plan, ftype } = L, b = plan.b; if (!b) return;
    const dir = S ? 1 : -1, hF = S ? b.z0 : b.z0 + b.d, hB = S ? b.z0 + b.d : b.z0;
    const doorX = b.x0 + (plan.doorI >= 0 ? plan.doorI + 0.5 : b.w / 2);
    const n = Math.max(1, Math.round(W / 2.5)), step = W / n, gi = clamp(Math.round((doorX - x0) / step - 0.5), 0, n - 1), gx = x0 + (gi + 0.5) * step;
    const broken = 0.03 + dm * 0.42;
    ctx.fence(ftype, x0, fz, x1, fz, { gaps: [[gi * step, (gi + 1) * step]], skip: broken, rng });
    ctx.fence(ftype, x0, z0, x0, z1, { skip: broken, rng });
    ctx.fence(ftype, x1, z0, x1, z1, { skip: broken, rng });
    const bn = Math.max(1, Math.round(W / 2.5)), bg = rng.chance(0.3) ? [[rng.int(1, Math.max(1, bn - 2)) * step, 0]] : undefined; if (bg) bg[0][1] = bg[0][0] + step;
    ctx.fence(ftype, x0, bz, x1, bz, { gaps: bg, skip: broken, rng });
    ctx.rects.push({ t: 'fence', a: [x0, fz], b: [x1, fz] });
    // ворота: столбы и открытые створки
    if (ftype !== 'fenceChain' && dm < 0.6 && rng.chance(0.6)) {
      for (const sd of [-1, 1]) {
        ctx.put('pillar', gx + sd * step / 2, fz, 0, { mask: 0, flag: OC.FENCE });
        if (rng.chance(0.8)) ctx.put('gateLeaf', gx + sd * (step / 2 - 0.12), fz + dir * 0.78, HALF, { mask: 0, flag: 0 });
      }
    }
    // дорожка от калитки к двери
    const midz = (fz + hF) / 2;
    ctx.paint(2, g => {
      g.strokeStyle = rgba2(rng.chance(0.5) ? 0x9a968c : 0x7d6a4a, 0.9); g.lineWidth = 1.25; g.lineCap = 'butt'; g.lineJoin = 'miter';
      g.beginPath(); g.moveTo(gx, fz - dir * 0.8); g.lineTo(gx, midz); g.lineTo(doorX, midz); g.lineTo(doorX, hF); g.stroke();
    });
    ctx.matRect(Math.min(gx, doorX) - 0.6, Math.min(fz, hF) - 0.2, Math.max(gx, doorX) + 0.6, Math.max(fz, hF) + 0.2, MT.DIRT);
    // окраска двора и огород
    const back = S ? [x0 + 1.5, hB + 1.5, x1 - 1.5, bz - 1.5] : [x0 + 1.5, bz + 1.5, x1 - 1.5, hB - 1.5];
    const front = S ? [x0 + 1.5, fz + 1.8, x1 - 1.5, hF - 1.4] : [x0 + 1.5, hF + 1.4, x1 - 1.5, fz - 1.8];
    const tint = rng.pick([0x5c7a36, 0x6a8a3e, 0x7b7f44, 0x50702f, 0x687a3a]);
    let garden = null;
    if (okR(back) && back[2] - back[0] > 8 && back[3] - back[1] > 5 && rng.chance(0.65)) {
      const gw = rng.range(6, Math.min(14, back[2] - back[0])), gd = rng.range(3.5, Math.min(8, back[3] - back[1]));
      const gx0 = rng.range(back[0], back[2] - gw), gz0 = rng.range(back[1], back[3] - gd); garden = [gx0, gz0, gx0 + gw, gz0 + gd];
      ctx.mark(gx0, gz0, gx0 + gw, gz0 + gd, OC.KEEP);
    }
    ctx.paint(1, g => {
      g.fillStyle = rgba2(tint, 0.38); g.fillRect(x0, z0, L.W, L.D);
      g.fillStyle = rgba2(0x7a6548, 0.5); g.fillRect(x0, Math.min(fz, fz + dir * 2.4), W, 2.4);
      g.fillStyle = rgba2(0x6e6a5e, 0.5); g.fillRect(b.x0 - 1.4, b.z0 - 1.4, b.w + 2.8, b.d + 2.8);
      if (garden) {
        g.fillStyle = 'rgba(88,68,44,0.92)'; g.fillRect(garden[0], garden[1], garden[2] - garden[0], garden[3] - garden[1]);
        g.strokeStyle = 'rgba(52,38,24,0.8)'; g.lineWidth = 0.18;
        for (let zz = garden[1] + 0.5; zz < garden[3]; zz += 0.8) { g.beginPath(); g.moveTo(garden[0], zz); g.lineTo(garden[2], zz); g.stroke(); }
        g.strokeStyle = 'rgba(96,130,60,0.7)'; g.lineWidth = 0.1;
        for (let zz = garden[1] + 0.9; zz < garden[3]; zz += 0.8) { g.beginPath(); g.moveTo(garden[0] + 0.3, zz); g.lineTo(garden[2] - 0.3, zz); g.stroke(); }
      }
    });
    // хозпостройки и вещи
    const war = dm > 0.5;
    if (rng.chance(0.55)) tryPut(ctx, rng, 'shed', back, 10, {});
    if (rng.chance(0.2)) { const px = rng.chance(0.5) ? x0 + 2.4 : x1 - 2.4, pz = S ? rng.range(hB + 5, bz - 4) : rng.range(bz + 4, hB - 5); if (pz && ctx.put('garage', px, pz, 0, {})) { /* гараж у забора */ } }
    if (rng.chance(0.3)) tryPut(ctx, rng, 'outhouse', back, 8, {});
    if (rng.chance(0.45)) tryPut(ctx, rng, 'woodpile', back, 8, {});
    if (rng.chance(0.2)) tryPut(ctx, rng, 'well', back, 6, {});
    if (rng.chance(0.12)) tryPut(ctx, rng, 'haystack', back, 6, {});
    if (rng.chance(0.14)) tryPut(ctx, rng, 'hayBale', back, 6, {});
    for (let i = rng.int(0, 3); i > 0; i--) tryPut(ctx, rng, rng.chance(0.15) ? 'barrelRed' : 'barrel', back, 5, {});
    for (let i = rng.int(0, 2); i > 0; i--) tryPut(ctx, rng, 'crate', back, 5, {});
    if (rng.chance(0.14)) tryPut(ctx, rng, 'pallets', back, 5, {});
    if (rng.chance(0.12)) tryPut(ctx, rng, 'tires', back, 5, {});
    if (rng.chance(0.14)) tryPut(ctx, rng, 'bench', front, 5, {});
    if (rng.chance(war ? 0.45 : 0.3)) tryPut(ctx, rng, war ? 'carWreck' : 'car', front, 8, { v: rng.int(0, 4) });
    // деревья (сад)
    const nt = L.orchard ? rng.int(5, 10) : rng.int(2, 6);
    for (let i = 0; i < nt; i++) {
      const dead = war && rng.chance(0.4), nm = dead ? 'treeDead' : rng.pick(['treeOak', 'treeBirch', 'treeOak']);
      const r = rng.chance(0.8) ? back : [x0 + 1.5, z0 + 1.5, x1 - 1.5, z1 - 1.5]; if (!okR(r)) continue;
      const p = posIn(rng, r); ctx.tree(nm, p[0], p[1], rng.range(0.55, 0.95));
    }
    // следы боёв: завалы вокруг дома, мусор
    if (dm > 0.3) {
      const nr = 1 + Math.floor(dm * 4);
      for (let i = 0; i < nr; i++) {
        const a = rng.range(0, TAU), rr = Math.max(b.w, b.d) * 0.5 + rng.range(1.6, 3.2), px = b.cx + Math.cos(a) * rr * (b.w / Math.max(b.w, b.d)) * 1.15, pz = b.cz + Math.sin(a) * rr * (b.d / Math.max(b.w, b.d)) * 1.15;
        ctx.put(rng.pick(['rubbleS', 'rubbleS', 'rubbleM', 'rubbleL']), px, pz, rng.range(0, TAU), { v: rng.int(0, 2), mask: OC.ROAD | OC.BLD | OC.TREE | OC.FENCE | OC.PROP });
      }
      for (let i = rng.int(1, 3); i > 0; i--) tryPut(ctx, rng, 'debrisFlat', [x0 + 2, z0 + 2, x1 - 2, z1 - 2], 4, { v: rng.int(0, 2), mask: OC.ROAD | OC.BLD | OC.TREE | OC.FENCE });
    }
  }
  const rgba2 = (h, a) => 'rgba(' + ((h >> 16) & 255) + ',' + ((h >> 8) & 255) + ',' + (h & 255) + ',' + a + ')';

  /* ---------- лесной пояс по периметру ---------- */
  function forestBelt(ctx, margin, dense) {
    const OC = OCm(), rng = ctx.rng.fork(5150), step = dense || 6;
    for (let z = ctx.z0 + 2; z < ctx.z1; z += step) for (let x = ctx.x0 + 2; x < ctx.x1; x += step) {
      const e = Math.min(x - ctx.x0, ctx.x1 - x, z - ctx.z0, ctx.z1 - z); if (e > margin) continue;
      if (e > margin * 0.55 && rng.chance(0.3)) continue;
      const px = x + rng.range(-step * 0.45, step * 0.45), pz = z + rng.range(-step * 0.45, step * 0.45), k = rng.next();
      ctx.tree(k < 0.42 ? 'treePine' : k < 0.66 ? 'treeBirch' : k < 0.9 ? 'treeOak' : 'treeDead', px, pz, rng.range(0.95, 1.5));
    }
  }

  /* ---------- баррикады и блокпосты ---------- */
  /** Окоп из мешков с ёжиками и ящиками. ang — ориентация линии мешков (ry). */
  function barricade(ctx, x, z, ang, rng, big) {
    const OC = OCm(), M = OC.BLD | OC.TREE | OC.FENCE | OC.PROP | OC.KEEP, c = Math.cos(ang), s = Math.sin(ang);
    const lx = (a, b) => [x + a * c + b * s, z - a * s + b * c];
    for (let i = -1; i <= 1; i++) { const p = lx(i * 2.05, 0); ctx.put('sandbags', p[0], p[1], ang, { mask: M, v: rng.int(0, 1) }); }
    if (big) for (const i of [-1.5, 1.5]) { const p = lx(i * 2.05, -0.75); ctx.put('sandbags', p[0], p[1], ang, { mask: M, v: rng.int(0, 1) }); }
    for (const i of [-1.7, 1.9]) { const p = lx(i, 2.0 + rng.range(0, 0.6)); if (rng.chance(0.75)) ctx.put('hedgehog', p[0], p[1], rng.range(0, 3), { mask: M }); }
    const p = lx(rng.range(-1, 1), -1.7); if (rng.chance(0.7)) ctx.put(rng.pick(['crate', 'barrel', 'barrelRed']), p[0], p[1], rng.range(0, 3), { mask: M });
  }
  /** Блокпост поперёк дороги у края карты: бетонные блоки, ёжики, мешки (оставляя проход). */
  function roadBlock(ctx, road, atEnd, rng) {
    const OC = OCm(), M = OC.BLD | OC.TREE | OC.FENCE | OC.PROP, ax = road.axis === 'x', u = atEnd ? road.a1 - 15 : road.a0 + 15, dir = atEnd ? 1 : -1;
    const P = (uu, v) => ax ? [uu, road.c + v] : [road.c + v, uu];
    const half = road.w / 2;
    for (let v = -half + 1.2; v < half - 1; v += 2.1) {
      if (Math.abs(v - 0.6) < 1.5) continue;                                    // проезд
      const p = P(u, v); ctx.put(rng.chance(0.6) ? 'jersey' : 'concBlock', p[0], p[1], ax ? HALF : 0, { mask: M });
    }
    for (const v of [-half + 0.8, 1.9, half - 0.8]) { const p = P(u - dir * 3, v + rng.range(-0.3, 0.3)); ctx.put('hedgehog', p[0], p[1], rng.range(0, 3), { mask: M }); }
    const pp = P(u + dir * 3, half - 1.2); barricade(ctx, pp[0], pp[1], ax ? HALF : 0, rng, false);
  }

  /** Опоры ЛЭП вдоль дороги. off — смещение от оси. */
  function poles(ctx, road, spacing, off, rng) {
    const ax = road.axis === 'x';
    for (let u = road.a0 + 28 + rng.range(0, 10); u < road.a1 - 24; u += spacing) {
      const p = ax ? [u, road.c + off] : [road.c + off, u];
      ctx.put('powerPole', p[0], p[1], ax ? 0 : HALF, { mask: Maps.OC.BLD | Maps.OC.TREE | Maps.OC.PROP });
    }
  }

  /** Брошенные машины и обломки вдоль дороги (на обочинах и частично на проезжей части). */
  function roadDebris(ctx, road, n, rng, o) {
    const OC = OCm(), ax = road.axis === 'x', M = OC.BLD | OC.TREE | OC.FENCE | OC.PROP | OC.KEEP; o = o || {};
    for (let i = 0; i < n; i++) {
      const u = rng.range(road.a0 + 25, road.a1 - 25), v = rng.range(-road.w / 2 + 1.4, road.w / 2 - 1.4), p = ax ? [u, road.c + v] : [road.c + v, u];
      const k = rng.next(), ry = (ax ? 0 : HALF) + rng.range(-0.35, 0.35);
      if (k < 0.5) ctx.put('carWreck', p[0], p[1], ry, { v: rng.int(0, 1), mask: M });
      else if (k < 0.62) ctx.put('car', p[0], p[1], ry, { v: rng.int(0, 4), mask: M });
      else if (k < 0.7) ctx.put('truck', p[0], p[1], ry, { mask: M });
      else if (k < 0.84) ctx.put(rng.pick(['rubbleS', 'rubbleM']), p[0], p[1], rng.range(0, 3), { v: rng.int(0, 2), mask: M });
      else if (k < 0.92) ctx.put('tires', p[0], p[1], 0, { mask: M });
      else ctx.put('debrisFlat', p[0], p[1], rng.range(0, 3), { v: rng.int(0, 2), mask: M });
    }
  }

  /** Воронки на дороге (в плане!): n штук. */
  function roadCraters(ctx, road, n, rng) {
    for (let i = 0; i < n; i++) {
      const u = rng.range(road.a0 + 30, road.a1 - 30), v = rng.range(-road.w / 2 + 1, road.w / 2 - 1);
      ctx.crater(road.axis === 'x' ? u : road.c + v, road.axis === 'x' ? road.c + v : u, rng.range(1.8, 3.2));
    }
  }

  /** Сад/заброшенный участок: деревья без здания. */
  function orchard(ctx, r, rng, dm) {
    const OC = OCm();
    if (r[2] - r[0] < 4 || r[3] - r[1] < 4) return;
    ctx.mark(r[0], r[1], r[2], r[3], OC.LOT);
    ctx.paint(1, g => { g.fillStyle = 'rgba(88,120,52,0.35)'; g.fillRect(r[0], r[1], r[2] - r[0], r[3] - r[1]); });
    const n = Math.floor((r[2] - r[0]) * (r[3] - r[1]) / 40);
    for (let i = 0; i < n; i++) { const p = posIn(rng, r); ctx.tree(dm > 0.5 && rng.chance(0.4) ? 'treeDead' : rng.pick(['treeOak', 'treeBirch']), p[0], p[1], rng.range(0.6, 1)); }
  }

  /** Площадь: бетонная плитка, скамейки, фонари, урны. rect — [x0,z0,x1,z1]. */
  function plaza(ctx, r, rng) {
    const OC = OCm();
    ctx.matRect(r[0], r[1], r[2], r[3], MT.CONC); ctx.mark(r[0], r[1], r[2], r[3], OC.LOT);
    ctx.paint(2, g => {
      g.fillStyle = 'rgba(138,134,124,0.95)'; g.fillRect(r[0], r[1], r[2] - r[0], r[3] - r[1]);
      g.strokeStyle = 'rgba(70,68,62,0.4)'; g.lineWidth = 0.05;
      for (let x = r[0]; x <= r[2]; x += 1.5) { g.beginPath(); g.moveTo(x, r[1]); g.lineTo(x, r[3]); g.stroke(); }
      for (let z = r[1]; z <= r[3]; z += 1.5) { g.beginPath(); g.moveTo(r[0], z); g.lineTo(r[2], z); g.stroke(); }
      for (let i = 0; i < 60; i++) { g.fillStyle = 'rgba(50,46,40,0.25)'; g.fillRect(rng.range(r[0], r[2]), rng.range(r[1], r[3]), rng.range(0.3, 1.4), rng.range(0.2, 0.8)); }
    });
  }

  /** Ряд частных участков вдоль x в полосе [za,zb] фасадом face. st={id}. dmFn(x,z) — разрушенность. */
  function rowLots(ctx, xa, xb, za, zb, face, st, dmFn, o) {
    const OC = OCm(), rg = ctx.rng.fork(st.id + 7); o = o || {};
    let x = xa;
    while (x < xb - 15) {
      const w = rg.pick([20, 22.5, 25, 27.5, 30]); let x1 = Math.min(x + w, xb);
      if (xb - x1 < 15) x1 = xb;
      if (x1 - x < 17.5) break;
      if (!ctx.free(x + 1.1, za + 1.1, x1 - 1.1, zb - 1.1, OC.LOT | OC.ROAD | OC.BLD)) { x += 2.5; continue; }
      lot(ctx, x, za, x1, zb, face, st.id++, { dm: dmFn((x + x1) / 2, (za + zb) / 2), orchard: rg.chance(0.15), furn: o.furn });
      x = x1;
    }
    if (xb - x >= 8 && ctx.free(x + 0.5, za + 0.5, xb - 0.5, zb - 0.5, OC.LOT | OC.ROAD | OC.BLD)) orchard(ctx, [x + 0.5, za + 0.5, xb - 0.5, zb - 0.5], rg, dmFn(x, za));
  }


  /** Внешний пояс карты: окраины с участками, дачами и садами. side: 'W'/'E' — боковая колонка (два ряда участков),
   *  'N'/'S' — верхний/нижний пояс (ряд у ближней дороги + дачи или сад за ним). */
  function outerBlock(ctx, r, side, st, dmFn, rng) {
    const [x0, z0, x1, z1] = r, zm = (z0 + z1) / 2, D = 28;
    if (side === 'W' || side === 'E') {
      rowLots(ctx, x0, x1, z0, zm, 'S', st, dmFn); rowLots(ctx, x0, x1, zm, z1, 'N', st, dmFn); return;
    }
    const north = side === 'N', fa = north ? [z1 - D, z1] : [z0, z0 + D], rear = north ? [z0, z1 - D - 1] : [z0 + D + 1, z1];
    rowLots(ctx, x0, x1, fa[0], fa[1], north ? 'N' : 'S', st, dmFn);
    if (rear[1] - rear[0] > 14) {
      const rc = [x0 + 1, rear[0], x1 - 1, rear[1]];
      if (rng.chance(0.6)) allotments(ctx, rc, rng.fork(1), dmFn); else orchard(ctx, rc, rng.fork(2), dmFn(x0, rear[0]));
    }
  }

  /** Дачные участки: сетка огороженных грядок с сараями. rect — [x0,z0,x1,z1]. */
  function allotments(ctx, r, rng, dm) {
    const OC = OCm(), pw = 12.5, pd = 15;
    const nx = Math.floor((r[2] - r[0]) / pw), nz = Math.floor((r[3] - r[1]) / pd);
    if (nx < 1 || nz < 1) return;
    const ox = r[0] + ((r[2] - r[0]) - nx * pw) / 2, oz = r[1] + ((r[3] - r[1]) - nz * pd) / 2;
    ctx.mark(r[0], r[1], r[2], r[3], OC.LOT);
    for (let j = 0; j < nz; j++) for (let i = 0; i < nx; i++) {
      const x0 = ox + i * pw, z0 = oz + j * pd, x1 = x0 + pw, z1 = z0 + pd, k = rng.fork(i * 31 + j * 17 + 5), d = dm(x0 + pw / 2, z0 + pd / 2);
      const ft = k.pick(['fenceWood', 'fenceChain', 'fenceMetal']);
      const gx = [[(k.int(0, 3)) * 2.5, 0]]; gx[0][1] = gx[0][0] + 2.5;
      ctx.fence(ft, x0, z0, x1, z0, { skip: 0.05 + d * 0.4, rng: k }); ctx.fence(ft, x0, z0, x0, z1, { skip: 0.05 + d * 0.4, rng: k });
      if (i === nx - 1) ctx.fence(ft, x1, z0, x1, z1, { skip: 0.05 + d * 0.4, rng: k });
      if (j === nz - 1) ctx.fence(ft, x0, z1, x1, z1, { skip: 0.05 + d * 0.4, rng: k, gaps: gx });
      const tint = k.pick([0x5c7a36, 0x6a8a3e, 0x7b7f44, 0x687a3a]);
      ctx.paint(1, g => {
        g.fillStyle = 'rgba(' + ((tint >> 16) & 255) + ',' + ((tint >> 8) & 255) + ',' + (tint & 255) + ',0.4)'; g.fillRect(x0, z0, pw, pd);
        if (k.chance(0.75)) { g.fillStyle = 'rgba(88,68,44,0.92)'; g.fillRect(x0 + 2, z0 + 5, pw - 4, pd - 9); g.strokeStyle = 'rgba(52,38,24,0.75)'; g.lineWidth = 0.16; for (let zz = z0 + 5.4; zz < z0 + pd - 4; zz += 0.75) { g.beginPath(); g.moveTo(x0 + 2, zz); g.lineTo(x1 - 2, zz); g.stroke(); } }
      });
      ctx.mark(x0 + 2, z0 + 5, x1 - 2, z0 + pd - 4, OC.KEEP);
      if (k.chance(0.8)) ctx.put('shed', x0 + k.range(2, pw - 2), z0 + k.range(1.8, 3.4), k.pick([0, Math.PI]), {});
      if (k.chance(0.2)) ctx.put('outhouse', x1 - 1.5, z1 - 1.5, 0, {});
      if (k.chance(0.35)) ctx.tree(k.pick(['treeOak', 'treeBirch']), x0 + k.range(1.5, pw - 1.5), z1 - 2.2, k.range(0.55, 0.85));
      if (d > 0.4 && k.chance(0.5)) tryPut(ctx, k, k.pick(['rubbleS', 'debrisFlat']), [x0 + 2, z0 + 2, x1 - 2, z1 - 2], 3, { v: k.int(0, 2), mask: OC.ROAD | OC.BLD | OC.TREE });
    }
  }

  return { tryPut, lot, rowLots, outerBlock, allotments, forestBelt, barricade, roadBlock, poles, roadDebris, roadCraters, orchard, plaza, WALLS, ROOFS, posIn, okR };
})();

/* ===== 55_gostomel.js ===== */
/* ============================================================
   «Гостомель» — частный сектор: улицы с палисадниками, дворы с заборами и калитками, школа, ферма,
   гаражный кооператив, площадь у магазина, баррикады у перекрёстка, лес по периметру. Размер 480×480 м: плотное ядро 320×320 м и внешний пояс окраин, дач и садов.
   Центр боёв — перекрёсток (−18, 6): чем ближе, тем больше руин, воронок и завалов.
   ============================================================ */
(() => {
  const HALF = Math.PI / 2;
  const PAL = {
    grassD: 0x4b6030, grassL: 0x6d8340, dirt: 0x7a6548, dry: 0x8a8450, dryK: 0.5, dirtK: 0.8,
    dirtRoad: 0x7b6a4e, asphalt: 0x4b4d50, found: 0x77736a, walk: 0x8d8b84, skirt: 0x3c4e29, mini: 0x4d6236
  };
  const CEN = { x: -18, z: 6 };
  /** Разрушенность 0..1 в точке (центр боёв — перекрёсток). */
  function dmgAt(x, z) {
    const d = Math.hypot(x - CEN.x, (z - CEN.z) * 1.1); let v = Math.max(0, 1 - d / 140); v = v * v * 1.25 + (fbm(x * 0.03, z * 0.03, 2, 77) - 0.5) * 0.4;
    return clamp(v, 0, 1);
  }

  Maps.reg('gostomel', {
    name: 'Гостомель', half: 240, amp: 3.4, baseMat: MT.GRASS, palette: PAL, grassK: 1, dryGrass: 0.18, minReach: 0.55, caps: 5,
    plan(ctx) {
      const OC = Maps.OC, rng = ctx.rng.fork(1), H = ctx.half, MK = MapKit;
      /* ---------- улицы (грунтовые первыми — асфальт рисуется поверх на перекрёстках) ---------- */
      const rE1 = ctx.road('x', -146, 5.5, 'dirt', -H, H), rE2 = ctx.road('x', 146, 5.5, 'dirt', -H, H), rE3 = ctx.road('z', -146, 5.5, 'dirt', -H, H), rE4 = ctx.road('z', 146, 5.5, 'dirt', -H, H);
      const rD1 = ctx.road('x', -78, 5.5, 'dirt', -H, H), rD2 = ctx.road('x', 82, 5.5, 'dirt', -H, H);
      const rD3 = ctx.road('z', -88, 5.5, 'dirt', -H, H), rD4 = ctx.road('z', 66, 5.5, 'dirt', -H, H);
      const rA1 = ctx.road('x', 0, 8, 'asphalt', -H, H, { lines: true }), rA2 = ctx.road('z', -18, 7, 'asphalt', -H, H, { lines: true });
      const BX = [[-138, -92.25], [-83.75, -23], [-13, 61.75], [70.25, 138]], BZ = [[-138, -82.25], [-73.75, -5.5], [5.5, 77.75], [86.25, 138]];

      /* ---------- воронки на дорогах и обломки (воронки — до рельефа) ---------- */
      MK.roadCraters(ctx, rA1, 5, rng.fork(2)); MK.roadCraters(ctx, rA2, 4, rng.fork(3)); MK.roadCraters(ctx, rD1, 1, rng.fork(4)); MK.roadCraters(ctx, rD3, 1, rng.fork(5));

      /* ---------- особые места ---------- */
      // Школа: блок 3 этажа, двор с забором, футбольное поле, детская площадка
      {
        const yx0 = -8, yz0 = 11, yx1 = 56, yz1 = 72;
        ctx.mark(BX[2][0], BZ[2][0], BX[2][1], BZ[2][1], OC.LOT);
        ctx.building({ kind: 'block', x0: 2, z0: 17, w: 26, d: 11, floors: 5, sections: [{ x: 0, a: 5 }, { x: 13, a: 5 }], style: { wall: 'plaster', wallCol: 0xe6dcb4, roof: 'flat' }, ruin: dmgAt(15, 22) > 0.35 ? 1 : 0, furn: 0.8 });
        const fr = ctx.rng.fork(11);
        ctx.detail(() => {
          const ft = 'fenceMetal', gapN = [[(yx1 - yx0) / 2 - 3, (yx1 - yx0) / 2 + 3]];
          ctx.fence(ft, yx0, yz0, yx1, yz0, { gaps: [[24, 29]], skip: 0.08, rng: fr }); ctx.fence('fenceChain', yx0, yz1, yx1, yz1, { skip: 0.1, rng: fr, gaps: [[30, 33]] });
          ctx.fence('fenceChain', yx0, yz0, yx0, yz1, { skip: 0.1, rng: fr }); ctx.fence('fenceChain', yx1, yz0, yx1, yz1, { skip: 0.1, rng: fr });
          for (const sd of [-1, 1]) ctx.put('pillar', yx0 + 26.5 + sd * 2.5, yz0, 0, { mask: 0, flag: OC.FENCE });
          // поле
          ctx.paint(1, g => {
            g.fillStyle = 'rgba(98,140,60,0.55)'; g.fillRect(yx0, yz0, yx1 - yx0, yz1 - yz0);
            g.fillStyle = 'rgba(112,160,64,0.8)'; g.fillRect(10, 40, 44, 26);
            g.strokeStyle = 'rgba(236,236,226,0.85)'; g.lineWidth = 0.14;
            g.strokeRect(11, 41, 42, 24); g.beginPath(); g.moveTo(32, 41); g.lineTo(32, 65); g.stroke(); g.beginPath(); g.arc(32, 53, 4, 0, TAU); g.stroke();
            g.strokeRect(11, 47, 5, 12); g.strokeRect(48, 47, 5, 12);
            g.strokeStyle = 'rgba(150,100,70,0.55)'; g.lineWidth = 2.4; g.beginPath(); g.ellipse(32, 53, 29, 17, 0, 0, TAU); g.stroke();
            g.fillStyle = 'rgba(140,136,126,0.9)'; g.fillRect(34, 20, 20, 14);                         // площадка
            g.fillStyle = 'rgba(126,120,108,0.9)'; g.fillRect(yx0 + 22, yz0, 14, 6);                    // вход
          });
          ctx.matRect(34, 20, 54, 34, MT.CONC);
          for (const p of [[38, 24], [42, 24]]) ctx.put('swing', p[0], p[1], 0, {});
          ctx.put('slide', 49, 25, HALF, {}); ctx.put('sandbox', 50, 31, 0, {}); ctx.put('bench', 37, 32, 0, {}); ctx.put('bench', 44, 32, 0, {});
          for (let i = 0; i < 22; i++) { const x = fr.range(yx0 + 2, yx1 - 2), z = fr.range(yz0 + 3, yz1 - 2); if (fr.chance(0.5)) ctx.tree(fr.pick(['treeOak', 'treeBirch']), x, z, fr.range(0.8, 1.2)); }
          for (let i = 0; i < 4; i++) MK.tryPut(ctx, fr, fr.pick(['car', 'carWreck']), [yx0 + 3, 12, 22, 16], 5, { v: fr.int(0, 3) });
          MK.tryPut(ctx, fr, 'dumpster', [4, 32, 30, 38], 6, {}); MK.tryPut(ctx, fr, 'dumpster', [4, 32, 30, 38], 6, {});
          for (let i = 0; i < 6; i++) MK.tryPut(ctx, fr, fr.pick(['rubbleS', 'rubbleM', 'debrisFlat']), [yx0 + 2, yz0 + 3, yx1 - 2, yz1 - 3], 3, { v: fr.int(0, 2) });
          MK.barricade(ctx, 14, 36, 0.2, fr, false);
        });
        ctx.crater(40, 52, 2.6); ctx.crater(-2, 40, 2.2);
      }
      // Ферма (юго-запад): амбар, дом, загон, стога, техника, пашня
      {
        const b = [BX[0][0], BZ[3][0], BX[0][1], BZ[3][1]], fr = ctx.rng.fork(12);
        ctx.mark(b[0], b[1], b[2], b[3], OC.LOT);
        const barn = ctx.building({
          kind: 'hall', x0: -128, z0: 108, w: 22, d: 12, floors: 1, open: true, style: { wall: 'plaster', wallCol: 0xc9b79c, roof: 'gable', roofCol: 0x6e7274 }, ruin: 1, furn: 1, face: 'S', doorI: 10,
          after: bb => { for (let i = 9; i < 13; i++) { Buildings.setH(bb, 0, 0, i, Buildings.E.BREACH); Buildings.setH(bb, 0, bb.d, i, Buildings.E.BREACH); } }
        });
        MK.lot(ctx, -138, 88, -112, 106, 'S', 901, { dm: 0.35, ftype: 'fenceWood', two: false });
        ctx.detail(() => {
          ctx.paint(1, g => {
            g.fillStyle = 'rgba(96,74,48,0.9)'; g.fillRect(-134, 122, 38, 14);
            g.strokeStyle = 'rgba(58,42,28,0.8)'; g.lineWidth = 0.22; for (let z = 122.4; z < 136; z += 0.9) { g.beginPath(); g.moveTo(-134, z); g.lineTo(-96, z); g.stroke(); }
            g.fillStyle = 'rgba(112,92,58,0.75)'; g.fillRect(-132, 94, 38, 12);
          });
          ctx.fence('fenceWood', -134, 107, -96, 107, { gaps: [[14, 19]], skip: 0.05, rng: fr }); ctx.fence('fenceWood', -96, 107, -96, 121, { skip: 0.1, rng: fr }); ctx.fence('fenceWood', -134, 107, -134, 121, { skip: 0.1, rng: fr });
          for (let i = 0; i < 6; i++) MK.tryPut(ctx, fr, 'haystack', [-136, 92, -94, 106], 8, {});
          for (let i = 0; i < 9; i++) MK.tryPut(ctx, fr, 'hayBale', [-136, 92, -94, 138], 6, {});
          MK.tryPut(ctx, fr, 'truck', [-130, 92, -100, 104], 8, {}); MK.tryPut(ctx, fr, 'carWreck', [-120, 94, -100, 104], 6, {});
          for (let i = 0; i < 4; i++) MK.tryPut(ctx, fr, 'tires', [-136, 92, -94, 138], 4, {}); for (let i = 0; i < 5; i++) MK.tryPut(ctx, fr, 'barrel', [-136, 92, -94, 138], 4, {});
          for (let i = 0; i < 3; i++) MK.tryPut(ctx, fr, 'woodpile', [-136, 92, -94, 138], 5, {}); MK.tryPut(ctx, fr, 'well', [-112, 94, -96, 106], 6, {});
          for (let i = 0; i < 12; i++) { const x = fr.range(-136, -94), z = fr.range(110, 137); if (z > 107) ctx.tree(fr.pick(['treeOak', 'treeBirch', 'treePine']), x, z, fr.range(0.8, 1.2)); }
        });
      }
      // Гаражный кооператив (северо-восток): ряды гаражей, мусор, ограда
      {
        const b = [BX[3][0], BZ[1][0], BX[3][1], BZ[1][1]], fr = ctx.rng.fork(13);
        ctx.mark(b[0], b[1], b[2], b[3], OC.LOT);
        ctx.detail(() => {
          const rows = [-66, -52.5, -38, -24.5];
          for (let r = 0; r < rows.length; r++) for (let i = 0; i < 10; i++) {
            if (fr.chance(0.08)) continue;
            ctx.put('garage', 80 + i * 3.7, rows[r], 0, { mask: OC.ROAD | OC.TREE | OC.BLD | OC.KEEP });
          }
          const rx0 = 76, rx1 = 122, rz0 = -72, rz1 = -16;
          ctx.fence('fenceChain', rx0, rz0, rx1, rz0, { gaps: [[18, 23]], skip: 0.1, rng: fr }); ctx.fence('fenceChain', rx0, rz1, rx1, rz1, { skip: 0.1, rng: fr, gaps: [[20, 25]] });
          ctx.fence('fenceChain', rx0, rz0, rx0, rz1, { skip: 0.1, rng: fr }); ctx.fence('fenceChain', rx1, rz0, rx1, rz1, { skip: 0.1, rng: fr });
          ctx.paint(1, g => { g.fillStyle = 'rgba(112,108,98,0.75)'; g.fillRect(rx0, rz0, rx1 - rx0, rz1 - rz0); g.fillStyle = 'rgba(40,38,34,0.25)'; for (let i = 0; i < 40; i++) g.fillRect(fr.range(rx0, rx1), fr.range(rz0, rz1), fr.range(1, 3), fr.range(0.6, 1.6)); });
          ctx.matRect(rx0, rz0, rx1, rz1, MT.CONC);
          for (let i = 0; i < 5; i++) MK.tryPut(ctx, fr, 'dumpster', [rx0 + 2, rz0 + 2, rx1 - 2, rz1 - 2], 8, {});
          for (let i = 0; i < 4; i++) MK.tryPut(ctx, fr, 'carWreck', [rx0 + 2, rz0 + 2, rx1 - 2, rz1 - 2], 8, { v: fr.int(0, 1) });
          for (let i = 0; i < 7; i++) MK.tryPut(ctx, fr, fr.pick(['tires', 'barrel', 'barrelRed', 'crate', 'pallets']), [rx0 + 2, rz0 + 2, rx1 - 2, rz1 - 2], 6, {});
          for (let i = 0; i < 6; i++) MK.tryPut(ctx, fr, 'rubbleS', [rx0 + 2, rz0 + 2, rx1 - 2, rz1 - 2], 4, { v: fr.int(0, 2) });
          for (let i = 0; i < 24; i++) { const x = fr.range(124, 136), z = fr.range(-72, -8); ctx.tree(fr.pick(['treeBirch', 'treeOak', 'treePine']), x, z, fr.range(0.9, 1.3)); }
          for (let i = 0; i < 18; i++) { const x = fr.range(72, 124), z = fr.range(-14, -8); ctx.tree(fr.pick(['treeBirch', 'treeOak']), x, z, fr.range(0.9, 1.2)); }
        });
        ctx.building({ kind: 'house1', x0: 126, z0: -50, w: 8, d: 6, floors: 1, style: { wall: 'brick', wallCol: 0xe6d2c0, roof: 'gable', roofCol: 0x6e7274 }, ruin: 0, face: 'W', doorI: 3, furn: 0.5 });   // трансформаторная
      }
      // Площадь у магазина (угол центрального перекрёстка)
      {
        const pr = [-62, 9, -27, 34], fr = ctx.rng.fork(14);
        MK.plaza(ctx, pr, fr);
        ctx.building({ kind: 'house1', x0: -61, z0: 11, w: 12, d: 8, floors: 1, style: { wall: 'plaster', wallCol: 0xf0f0ea, roof: 'gable', roofCol: 0x4f7455 }, ruin: dmgAt(-55, 15) > 0.4 ? 1 : 0, face: 'S', doorI: 5, furn: 1 });
        ctx.detail(() => {
          ctx.put('well', -44, 24, 0, { mask: 0 });
          for (const p of [[-58, 24], [-52, 28], [-36, 20], [-32, 30]]) ctx.put('bench', p[0], p[1], p[1] > 25 ? Math.PI : 0, { mask: OC.BLD | OC.PROP });
          for (const p of [[-62, 30], [-48, 32], [-30, 12], [-28, 31]]) ctx.put('lampPost', p[0], p[1], 0, { mask: OC.BLD | OC.PROP });
          for (const p of [[-48, 12], [-35, 14]]) ctx.put('trashBin', p[0], p[1], 0, { mask: OC.BLD | OC.PROP });
          for (let i = 0; i < 3; i++) MK.tryPut(ctx, fr, fr.chance(0.5) ? 'car' : 'carWreck', [-60, 21, -28, 33], 6, { v: fr.int(0, 4), ry: fr.pick([0, Math.PI]) });
          MK.barricade(ctx, -30, 14, HALF, fr, false);
        });
        ctx.crater(-40, 18, 2.4);
        // оставшаяся часть квартала: дома вдоль южной дороги слева и жилой ряд сзади
        ctx.later(() => { });
      }

      /* ---------- обычные кварталы: два ряда участков, фасадом к ближайшей дороге ---------- */
      const st = { id: 100 };
      for (let iz = 0; iz < 4; iz++) for (let ix = 0; ix < 4; ix++) {
        const bx = BX[ix], bz = BZ[iz], zm = (bz[0] + bz[1]) / 2;
        MK.rowLots(ctx, bx[0], bx[1], bz[0], zm, 'S', st, dmgAt); MK.rowLots(ctx, bx[0], bx[1], zm, bz[1], 'N', st, dmgAt);
      }

      /* ---------- внешний пояс: окраины, дачи, сады (кольцо вокруг ядра) ---------- */
      {
        const e = H - 2, BXo = [[-e, -150.25]].concat(BX, [[150.25, e]]), BZo = [[-e, -150.25]].concat(BZ, [[150.25, e]]);
        for (let iz = 0; iz < 6; iz++) for (let ix = 0; ix < 6; ix++) {
          if (ix > 0 && ix < 5 && iz > 0 && iz < 5) continue;
          const side = iz === 0 ? 'N' : iz === 5 ? 'S' : ix === 0 ? 'W' : 'E';
          MK.outerBlock(ctx, [BXo[ix][0], BZo[iz][0], BXo[ix][1], BZo[iz][1]], side, st, dmgAt, ctx.rng.fork(300 + iz * 6 + ix));
        }
      }

      /* ---------- улицы: опоры, обломки, баррикады, блокпосты ---------- */
      for (const r of [rA1, rA2]) MK.poles(ctx, r, 34, r.w / 2 + 2.6, rng.fork(21 + r.id));
      for (const r of [rD1, rD2, rD3, rD4, rE1, rE2, rE3, rE4]) MK.poles(ctx, r, 40, -(r.w / 2 + 2.2), rng.fork(31 + r.id));
      MK.roadDebris(ctx, rA1, 12, rng.fork(41)); MK.roadDebris(ctx, rA2, 9, rng.fork(42)); for (const r of [rD1, rD2, rD3, rD4, rE1, rE2, rE3, rE4]) MK.roadDebris(ctx, r, 4, rng.fork(43 + r.id));
      for (const sx of [-1, 1]) MK.roadBlock(ctx, rA1, sx > 0, rng.fork(60 + sx));
      MK.roadBlock(ctx, rA2, false, rng.fork(63)); MK.roadBlock(ctx, rA2, true, rng.fork(64));
      MK.roadBlock(ctx, rD3, false, rng.fork(65)); MK.roadBlock(ctx, rD3, true, rng.fork(66)); MK.roadBlock(ctx, rD4, false, rng.fork(67)); MK.roadBlock(ctx, rD4, true, rng.fork(68));
      MK.roadBlock(ctx, rD1, false, rng.fork(69)); MK.roadBlock(ctx, rD1, true, rng.fork(70)); MK.roadBlock(ctx, rD2, false, rng.fork(71)); MK.roadBlock(ctx, rD2, true, rng.fork(72));
      ctx.later(() => {
        const rb = ctx.rng.fork(80);
        // укрепления у центрального перекрёстка и вдоль главной дороги
        for (const p of [[-30, -6.5, 0], [-6, 6.5, 0], [-18, -14, HALF], [-18, 15, HALF], [-48, 5.5, 0.1], [14, -5.5, -0.1], [-70, -5.5, 0], [34, 5.5, 0]]) MK.barricade(ctx, p[0], p[1], p[2], rb, true);
        for (const p of [[-22, -3], [-14, 3.2], [-26, 3.4], [-10, -3.3]]) ctx.put(rb.pick(['jersey', 'concBlock']), p[0], p[1], p[1] > 0 ? 0.15 : -0.1, { mask: OC.BLD | OC.TREE | OC.PROP });
        for (const p of [[-18, -2.5], [-18, 3], [-15, 0.5]]) ctx.put('signRoad', p[0] + 5, p[1] * 1.4, 0, { mask: OC.BLD | OC.TREE | OC.PROP });
      });
      MK.forestBelt(ctx, 22, 6);
      /* ---------- якоря геймплея ---------- */
      ctx.later(() => {
        ctx.autoSpawns(0, [-H + 26, -62, -H + 66, 62], 18, 5.5, -HALF);
        ctx.autoSpawns(1, [H - 66, -62, H - 26, 62], 18, 5.5, HALF);
        ctx.base(0, 'База СИНИХ', -H + 46, 0, 24);
        ctx.base(1, 'База КРАСНЫХ', H - 46, 0, 24);
        const spot = (x, z, r, mr) => ctx.openSpot(x, z, r, mr, { roadOnly: true });
        const b0 = spot(-H + 36, 0, 4.2, 10), b1 = spot(H - 36, 0, 4.2, 10); if (b0) ctx.bmps[0].push({ x: b0.x, z: b0.z, yaw: -HALF }); if (b1) ctx.bmps[1].push({ x: b1.x, z: b1.z, yaw: HALF });
        const b2 = spot(-H + 36, -5, 4.2, 12), b3 = spot(H - 36, 5, 4.2, 12); if (b2 && b0 && Math.hypot(b2.x - b0.x, b2.z - b0.z) > 9) ctx.bmps[0].push({ x: b2.x, z: b2.z, yaw: -HALF }); if (b3 && b1 && Math.hypot(b3.x - b1.x, b3.z - b1.z) > 9) ctx.bmps[1].push({ x: b3.x, z: b3.z, yaw: HALF });
        ctx.ensureCap('A', -42, 26, 9, 'Торговая площадь');
        ctx.ensureCap('B', -18, -6, 9, 'Перекрёсток');
        ctx.ensureCap('C', 32, 50, 9, 'Школа №1');
        ctx.ensureCap('D', -105, -30, 9, 'Западный квартал');
        ctx.ensureCap('E', 105, 30, 9, 'Восточный блокпост');
        ctx.landmark('Жилой квартал', -40, 48, 'urban');
        ctx.landmark('Парк', 15, -45, 'park');
      });
    }
  });
})();

/* ===== 56_bakhmut.js ===== */
/* ============================================================
   «Бахмут» — плотный город: сетка улиц с тротуарами, ряды 5- и 9-этажных панельных блоков с дворами
   (детские площадки, гаражи, парковки), частный сектор по углам, промзона на юге, дачные участки на севере.
   Разрушения растут к центру (0,0): выбитые окна, проломы в стенах, завалы, воронки, баррикады. Размер 440×440 м: плотный центр 280×280 м и внешний пояс кварталов, промзон и частного сектора.
   Блоки одинаковой планировки собираются клонами шаблона (как типовая серия).
   ============================================================ */
(() => {
  const HALF = Math.PI / 2;
  const PAL = {
    grassD: 0x575c3d, grassL: 0x777650, dirt: 0x6b5e47, dry: 0x8a8660, dryK: 0.65, dirtK: 0.7,
    dirtRoad: 0x6f6148, asphalt: 0x44464a, found: 0x6e6c66, walk: 0x8d8b84, skirt: 0x4a4a36, mini: 0x58593e
  };
  const dmgAt = (x, z) => clamp(1.2 - Math.hypot(x, z) / 135 + (fbm(x * 0.04, z * 0.04, 2, 91) - 0.5) * 0.5, 0, 1);
  const PANEL = [0xd8d6cc, 0xc9ccc4, 0xd4c9b0, 0xbec4bc, 0xd0cfc0, 0xe0d8c0];
  const GROUPS = [[4, 4], [4, 5], [5, 5], [4, 4, 4], [5, 5, 5], [4, 5, 5], [4], [5]];
  const gw = a => a.reduce((s, v) => s + 2 * v + 3, 0);

  /** Разбить ряд шириной width на группы секций с проездами. */
  function packRow(rng, width) {
    const out = []; let x = rng.range(0, 3), guard = 0;
    while (guard++ < 8) {
      const rem = width - 2 - x, fit = GROUPS.filter(a => gw(a) <= rem); if (!fit.length) break;
      const big = fit.slice().sort((p, q) => gw(q) - gw(p));
      const a = rng.chance(0.6) ? big[rng.int(0, Math.min(1, big.length - 1))] : rng.pick(fit);
      out.push({ x, a }); x += gw(a) + rng.range(7, 10);
    }
    return out;
  }

  /** Блок-панельный дом. Клонируется из шаблона (ключ — планировка + этажность + материал). */
  function block(ctx, x0, z0, a, floors, rng, dm) {
    const sections = []; let x = 0; for (const v of a) { sections.push({ x, a: v }); x += 2 * v + 3; }
    const ruin = clamp(Math.floor(dm * 4 + rng.range(-0.8, 0.6)), 0, 3), brick = rng.chance(0.25);
    const style = { wall: brick ? 'brick' : 'panel', wallCol: brick ? rng.pick([0xffffff, 0xf0e2d4, 0xe6d2c0]) : rng.pick(PANEL), roof: 'flat' };
    const plan = ctx.building({ kind: 'block', x0, z0, w: x, d: 11, floors, sections, style, ruin, furn: 0.45, tpl: { key: 'b' + a.join('-') + 'f' + floors + (brick ? 'k' : 'p'), variants: 2 } });
    // завалы у основания разрушенных стен
    if (ruin >= 2) for (let i = 0; i < ruin * 3; i++) {
      const side = rng.chance(0.5) ? -1.9 : 11 + 1.9, px = x0 + rng.range(2, x - 2), pz = z0 + side;
      ctx.put(rng.pick(['rubbleM', 'rubbleL', 'rubbleS']), px, pz, rng.range(0, TAU), { v: rng.int(0, 2), mask: Maps.OC.BLD | Maps.OC.PROP | Maps.OC.TREE | Maps.OC.WALK | Maps.OC.ROAD });
    }
    return plan;
  }

  /** Двор между рядами: площадка, гаражи, парковка, деревья, мусор. */
  function courtyard(ctx, r, rng, dm) {
    const OC = Maps.OC, MK = MapKit, cw = r[2] - r[0], cd = r[3] - r[1]; if (cw < 12 || cd < 10) return;
    ctx.mark(r[0], r[1], r[2], r[3], OC.LOT);
    ctx.paint(1, g => {
      g.fillStyle = 'rgba(104,98,84,0.5)'; g.fillRect(r[0], r[1], cw, cd);
      g.fillStyle = 'rgba(70,72,74,0.9)';                                                       // асфальтовые проезды/парковка
      const pz = r[1] + cd * rng.range(0.25, 0.5); g.fillRect(r[0], pz, cw, 4.5); ctx.matRect(r[0], pz, r[2], pz + 4.5, MT.ASPHALT);
      const px = r[0] + cw * rng.range(0.2, 0.7); g.fillRect(px, r[1], 4.5, cd); ctx.matRect(px, r[1], px + 4.5, r[3], MT.ASPHALT);
      g.fillStyle = 'rgba(226,222,208,0.45)'; for (let i = 0; i < 10; i++) g.fillRect(r[0] + 2 + i * 2.6, pz - 5.5, 0.12, 5);
      g.fillStyle = 'rgba(46,42,36,0.28)'; for (let i = 0; i < 30; i++) g.fillRect(rng.range(r[0], r[2]), rng.range(r[1], r[3]), rng.range(0.6, 2.4), rng.range(0.4, 1.6));
    });
    // детская площадка
    const plx = r[0] + cw * rng.range(0.15, 0.6), plz = r[1] + cd * rng.range(0.55, 0.8);
    ctx.put('swing', plx, plz, 0, {}); ctx.put('slide', plx + 5, plz + 0.5, HALF, {}); ctx.put('sandbox', plx + 3, plz + 4.2, 0, {}); ctx.put('bench', plx - 3, plz + 3, 0, {}); ctx.put('bench', plx + 8, plz + 3.4, Math.PI, {});
    // гаражный ряд
    if (rng.chance(0.7)) { const gz = r[3] - 3.6, gx = r[0] + rng.range(1, Math.max(1.2, cw * 0.3)), n = rng.int(3, 7); for (let i = 0; i < n; i++) if (gx + i * 6.7 < r[2] - 3 && !rng.chance(0.1)) ctx.put('garage', gx + i * 6.7, gz, HALF, {}); }
    // машины и мусор
    const war = dm > 0.55;
    for (let i = 0; i < rng.int(5, 10); i++) MK.tryPut(ctx, rng, rng.chance(war ? 0.5 : 0.2) ? 'carWreck' : 'car', r, 6, { v: rng.int(0, 4), ry: rng.pick([0, Math.PI, HALF, -HALF]) });
    for (let i = 0; i < rng.int(2, 4); i++) MK.tryPut(ctx, rng, 'dumpster', r, 6, {});
    for (let i = 0; i < rng.int(2, 5); i++) MK.tryPut(ctx, rng, rng.pick(['trashBin', 'barrel', 'crate', 'pallets', 'tires']), r, 4, {});
    for (let i = 0; i < Math.round(3 + dm * 8); i++) MK.tryPut(ctx, rng, rng.pick(['rubbleS', 'rubbleM', 'debrisFlat', 'rubbleL']), r, 4, { v: rng.int(0, 2) });
    // деревья
    for (let i = 0; i < rng.int(8, 14); i++) { const p = MK.posIn(rng, r); ctx.tree(dm > 0.6 && rng.chance(0.55) ? 'treeDead' : rng.pick(['treeBirch', 'treeOak', 'treeBirch']), p[0], p[1], rng.range(0.7, 1.15)); }
    if (dm > 0.45 && rng.chance(0.8)) MK.barricade(ctx, r[0] + cw * rng.range(0.3, 0.7), r[1] + cd * rng.range(0.3, 0.7), rng.range(0, 3), rng, false);
  }

  /** Плотный квартал: ряд(ы) блоков вдоль улиц + двор (rows: 2 — с двух сторон, 1 — только у нижней улицы и дачи за ним). */
  function dense(ctx, rect, rows, rng, thin) {
    const OC = Maps.OC, MK = MapKit, [ax0, az0, ax1, az1] = rect, W = ax1 - ax0;
    const rowZ = rows === 2 ? [az0 + 1, az1 - 12] : [az1 - 12];
    for (let q = 0; q < rowZ.length; q++) {
      const z0 = rowZ[q], groups = packRow(rng.fork(q + 3), W), dmv = dmgAt((ax0 + ax1) / 2, z0 + 5);
      for (let gi = 0; gi < groups.length; gi++) {
        const g = groups[gi], w = gw(g.a), x0 = Math.round(ax0 + g.x), dm = dmgAt(x0 + w / 2, z0 + 5);
        if (rng.chance(thin)) {               // слабое устройство: вместо дома — завал
          ctx.mark(x0 - 1, z0 - 1, x0 + w + 1, z0 + 12, OC.LOT);
          for (let i = 0; i < 3 + w / 8; i++) ctx.put(rng.pick(['rubbleL', 'rubbleM', 'rubbleL']), x0 + rng.range(2, w - 2), z0 + rng.range(2, 9), rng.range(0, 3), { v: rng.int(0, 2) });
          continue;
        }
        const floors = g.a.length <= 2 && rng.chance(0.38) ? 9 : 5;
        block(ctx, x0, z0, g.a, floors, rng.fork(gi * 7 + q), dm);
        // проезд справа от группы
        if (gi < groups.length - 1) {
          const px = x0 + w + 0.5, pw = 6;
          ctx.paint(2, gg => { gg.fillStyle = 'rgba(70,72,74,0.95)'; gg.fillRect(px, z0 - 1, pw, 13); });
          ctx.matRect(px, z0 - 1, px + pw, z0 + 12, MT.ASPHALT);
        }
      }
    }
    // двор
    if (rows === 2) {
      courtyard(ctx, [ax0 + 1, az0 + 1 + 11 + 3, ax1 - 1, az1 - 12 - 3], rng.fork(40), dmgAt((ax0 + ax1) / 2, (az0 + az1) / 2));
    } else {
      const zb = az1 - 12 - 3;
      MK.allotments(ctx, [ax0 + 1, az0 + 16, ax1 - 1, zb], rng.fork(41), (x, z) => dmgAt(x, z));
      MK.orchard(ctx, [ax0 + 1, az0 + 1, ax1 - 1, az0 + 16], rng.fork(42), dmgAt(ax0, az0));
    }
  }

  /** Промзона: ангары, склад, площадка с контейнерами и техникой. */
  function industrial(ctx, rect, rng, idx) {
    const OC = Maps.OC, MK = MapKit, [ax0, az0, ax1, az1] = rect, W = ax1 - ax0;
    ctx.mark(ax0, az0, ax1, az1, OC.LOT);
    ctx.paint(1, g => { g.fillStyle = 'rgba(112,108,98,0.85)'; g.fillRect(ax0 + 1, az0 + 1, W - 2, az1 - az0 - 2); g.fillStyle = 'rgba(40,38,34,0.25)'; for (let i = 0; i < 60; i++) g.fillRect(rng.range(ax0, ax1), rng.range(az0, az1), rng.range(1, 4), rng.range(0.6, 2)); });
    ctx.matRect(ax0 + 1, az0 + 1, ax1 - 1, az1 - 1, MT.CONC);
    const dm = dmgAt((ax0 + ax1) / 2, (az0 + az1) / 2);
    const halls = [[ax0 + 5, az0 + 5, 26, 14], [ax0 + 5, az0 + 26, 22, 12], [ax1 - 28, az0 + 8, 23, 15]];
    const nH = idx === 0 ? 3 : 2;
    for (let i = 0; i < nH; i++) {
      const h = halls[i], ru = clamp(Math.floor(dm * 3 + rng.range(-0.6, 0.8)), 0, 3);
      ctx.building({
        kind: 'hall', x0: Math.round(h[0]), z0: Math.round(h[1]), w: h[2], d: h[3], floors: 1, open: true, ruin: ru, furn: 1,
        style: { wall: i === 1 ? 'brick' : 'panel', wallCol: i === 1 ? 0xffffff : rng.pick(PANEL), roof: 'gable', roofCol: rng.pick([0x6e7274, 0x84705c, 0x5a6e8a]) },
        after: bb => { const cx = (bb.w >> 1) - 1; for (let q = 0; q < 4; q++) { Buildings.setH(bb, 0, 0, cx + q, Buildings.E.BREACH); Buildings.setH(bb, 0, bb.d, cx + q, Buildings.E.BREACH); } }
      });
    }
    ctx.detail(() => {
      const r = [ax0 + 2, az0 + 2, ax1 - 2, az1 - 2];
      ctx.fence('fenceMetal', ax0, az0, ax1, az0, { gaps: [[20, 27.5]], skip: 0.1, rng }); ctx.fence('fenceMetal', ax0, az1, ax1, az1, { skip: 0.12, rng });
      ctx.fence('fenceMetal', ax0, az0, ax0, az1, { skip: 0.12, rng }); ctx.fence('fenceMetal', ax1, az0, ax1, az1, { skip: 0.12, rng });
      for (let i = 0; i < 16; i++) MK.tryPut(ctx, rng, 'crate', r, 8, { s: rng.range(1.2, 2.4), v: rng.int(0, 1) });
      for (let i = 0; i < 8; i++) MK.tryPut(ctx, rng, 'pallets', r, 6, {});
      for (let i = 0; i < 8; i++) MK.tryPut(ctx, rng, rng.chance(0.2) ? 'barrelRed' : 'barrel', r, 6, {});
      for (let i = 0; i < 3; i++) MK.tryPut(ctx, rng, 'truck', r, 8, {});
      for (let i = 0; i < 3; i++) MK.tryPut(ctx, rng, 'dumpster', r, 6, {});
      for (let i = 0; i < 4; i++) MK.tryPut(ctx, rng, 'carWreck', r, 6, { v: rng.int(0, 1) });
      for (let i = 0; i < 5; i++) MK.tryPut(ctx, rng, rng.pick(['jersey', 'concBlock']), r, 6, {});
      for (let i = 0; i < 6; i++) MK.tryPut(ctx, rng, rng.pick(['rubbleM', 'rubbleL', 'rubbleS']), r, 4, { v: rng.int(0, 2) });
      for (let i = 0; i < 10; i++) { const p = MK.posIn(rng, [ax0 + 1, az1 - 7, ax1 - 1, az1 - 1]); ctx.tree(rng.pick(['treeDead', 'treeBirch']), p[0], p[1], rng.range(0.8, 1.2)); }
    });
  }

  /** Уличная жизнь: фонари, парковка, мусорки, знаки. */
  function streetLife(ctx, road, rng) {
    const OC = Maps.OC, ax = road.axis === 'x', M = OC.BLD | OC.TREE | OC.PROP | OC.FENCE | OC.KEEP;
    const P = (u, v) => ax ? [u, road.c + v] : [road.c + v, u];
    const inX = u => { for (const o of ctx.roads) if (o.axis !== road.axis && Math.abs(u - o.c) < o.w / 2 + o.walk + 1) return true; return false; };
    for (let u = road.a0 + 12; u < road.a1 - 12; u += 26) {
      if (inX(u)) continue;
      for (const s of [-1, 1]) { const p = P(u + (s > 0 ? 6 : 0), s * (road.w / 2 + road.walk * 0.5)); ctx.put('lampPost', p[0], p[1], ax ? 0 : HALF, { mask: M | OC.ROAD }); }
    }
    for (let u = road.a0 + 14; u < road.a1 - 14; u += rng.range(11, 16)) {
      if (inX(u) || inX(u + 4.5) || inX(u - 4.5)) continue;
      const s = rng.chance(0.5) ? -1 : 1, v = s * (road.w / 2 - 1.35), p = P(u, v), dm = dmgAt(p[0], p[1]);
      if (!rng.chance(0.45)) continue;
      const ry = (ax ? 0 : HALF) + (rng.chance(0.5) ? 0 : Math.PI) + rng.range(-0.05, 0.05);
      const k = rng.next();
      if (k < 0.18 + dm * 0.5) ctx.put('carWreck', p[0], p[1], ry, { v: rng.int(0, 1), mask: M });
      else ctx.put('car', p[0], p[1], ry, { v: rng.int(0, 4), mask: M });
    }
    for (let u = road.a0 + 20; u < road.a1 - 20; u += rng.range(18, 34)) {
      if (inX(u)) continue;
      const s = rng.chance(0.5) ? -1 : 1, p = P(u, s * (road.w / 2 + road.walk - 0.7));
      ctx.put(rng.pick(['trashBin', 'bench', 'trashBin']), p[0], p[1], (ax ? 0 : HALF) + (s > 0 ? Math.PI : 0), { mask: M | OC.ROAD });
    }
  }

  Maps.reg('bakhmut', {
    name: 'Бахмут', half: 220, amp: 1.25, baseMat: MT.GRASS, palette: PAL, grassK: 0.5, dryGrass: 0.45, minReach: 0.5, caps: 5,
    plan(ctx) {
      const OC = Maps.OC, rng = ctx.rng.fork(2), H = ctx.half, MK = MapKit, thin = Q.detail === 0 ? 0.28 : 0;
      const rx = [], rz = [];
      for (const c of [-80, 0, 80]) rx.push(ctx.road('x', c, 12, 'asphalt', -H, H, { lines: true, walk: 2.5, zebra: true }));
      for (const c of [-80, 0, 80]) rz.push(ctx.road('z', c, 12, 'asphalt', -H, H, { lines: true, walk: 2.5, zebra: true }));
      const AX = [[-140, -90], [-70, -10], [10, 70], [90, 140]], AZ = [[-140, -90], [-70, -10], [10, 70], [90, 140]];
      for (const c of [-150, 150]) rx.push(ctx.road('x', c, 12, 'asphalt', -H, H, { lines: true, walk: 2.5, zebra: true }));
      for (const c of [-150, 150]) rz.push(ctx.road('z', c, 12, 'asphalt', -H, H, { lines: true, walk: 2.5, zebra: true }));
      /* воронки на улицах (до рельефа) */
      for (const r of rx.concat(rz)) MK.roadCraters(ctx, r, 4, rng.fork(10 + r.id));
      for (let i = 0; i < 10; i++) { const a = rng.range(-70, 70), b = rng.range(-70, 70); if (Math.hypot(a, b) < 90) ctx.crater(a, b, rng.range(2, 4)); }

      /* ---------- кварталы ---------- */
      const st = { id: 500 };
      for (let iz = 0; iz < 4; iz++) for (let ix = 0; ix < 4; ix++) {
        const r = [AX[ix][0], AZ[iz][0], AX[ix][1], AZ[iz][1]], ar = rng.fork(100 + iz * 4 + ix);
        const corner = (ix === 0 || ix === 3) && (iz === 0 || iz === 3);
        if (corner) {                                  // частный сектор: ряд у улицы + ряд к краю карты
          const nearZ = iz === 0 ? r[3] : r[1];
          const za = iz === 0 ? r[3] - 25 : r[1], zb = iz === 0 ? r[3] : r[1] + 25, face = iz === 0 ? 'N' : 'S';
          MK.rowLots(ctx, r[0], r[2], za, zb, face, st, dmgAt);
          const zc = iz === 0 ? [r[1], r[3] - 25] : [r[1] + 25, r[3]];
          MK.rowLots(ctx, r[0], r[2], zc[0], zc[1], iz === 0 ? 'S' : 'N', st, dmgAt);
        } else if (iz === 3) industrial(ctx, r, ar, ix - 1);
        else if (iz === 0) dense(ctx, r, 1, ar, thin);
        else dense(ctx, r, 2, ar, thin);
      }
      /* ---------- внешний пояс: окраины, промзоны, частный сектор ---------- */
      {
        const e = H - 2, AXo = [[-e, -160]].concat(AX, [[160, e]]), AZo = [[-e, -160]].concat(AZ, [[160, e]]);
        for (let iz = 0; iz < 6; iz++) for (let ix = 0; ix < 6; ix++) {
          if (ix > 0 && ix < 5 && iz > 0 && iz < 5) continue;
          const r = [AXo[ix][0], AZo[iz][0], AXo[ix][1], AZo[iz][1]], ar = rng.fork(400 + iz * 6 + ix), corner = (ix === 0 || ix === 5) && (iz === 0 || iz === 5);
          const side = iz === 0 ? 'N' : iz === 5 ? 'S' : ix === 0 ? 'W' : 'E';
          if (corner) MK.outerBlock(ctx, r, side, st, dmgAt, ar);
          else if (iz === 5) industrial(ctx, r, ar, (ix + 1) % 3);
          else if (iz === 0) dense(ctx, r, 1, ar, Math.max(thin, 0.3));
          else if ((ix + iz) % 2) dense(ctx, r, 1, ar, Math.max(thin, 0.3));
          else MK.outerBlock(ctx, r, side, st, dmgAt, ar);
        }
      }
      /* ---------- улицы ---------- */
      for (const r of rx.concat(rz)) streetLife(ctx, r, rng.fork(60 + r.id));
      for (const r of rx.concat(rz)) MK.roadDebris(ctx, r, 10, rng.fork(70 + r.id));
      for (const r of rx.concat(rz)) { MK.roadBlock(ctx, r, false, rng.fork(80 + r.id)); MK.roadBlock(ctx, r, true, rng.fork(90 + r.id)); }
      ctx.later(() => {
        const rb = ctx.rng.fork(95);
        for (const p of [[-9, 0, HALF], [9, -2, HALF], [0, 9, 0], [0, -9, 0], [-12, 7, 0.3], [12, -7, 0.3]]) MK.barricade(ctx, p[0], p[1], p[2], rb, true);
        for (const ix of [-80, 80]) for (const iz of [0]) { MK.barricade(ctx, ix + 9, iz + 2, HALF, rb, false); MK.barricade(ctx, ix - 9, iz - 2, HALF, rb, false); }
        for (const p of [[-80, 80], [80, -80], [0, -80], [80, 0]]) MK.barricade(ctx, p[0] + 8, p[1] + 3, 0.4, rb, false);
        for (const p of [[-80, -80, 0.2], [80, 80, 1.2], [-3, 79, 0.1]]) ctx.put('busWreck', p[0] + 4, p[1] + 2, p[2], { mask: OC.BLD | OC.PROP | OC.TREE });
      });
      MK.forestBelt(ctx, 16, 6.5);
      /* ---------- якоря геймплея ---------- */
      ctx.later(() => {
        ctx.autoSpawns(0, [-H + 24, -60, -H + 66, 60], 18, 5, -HALF);
        ctx.autoSpawns(1, [H - 66, -60, H - 24, 60], 18, 5, HALF);
        ctx.base(0, 'База СИНИХ', -H + 45, 0, 24);
        ctx.base(1, 'База КРАСНЫХ', H - 45, 0, 24);
        const spot = (x, z, r, mr) => ctx.openSpot(x, z, r, mr, { roadOnly: true });
        const b0 = spot(-H + 36, 0, 4.2, 6), b1 = spot(H - 36, 0, 4.2, 6); if (b0) ctx.bmps[0].push({ x: b0.x, z: b0.z, yaw: -HALF }); if (b1) ctx.bmps[1].push({ x: b1.x, z: b1.z, yaw: HALF });
        const b2 = spot(-H + 48, 0, 4.2, 6), b3 = spot(H - 48, 0, 4.2, 6); if (b2 && b0 && Math.hypot(b2.x - b0.x, b2.z - b0.z) > 9) ctx.bmps[0].push({ x: b2.x, z: b2.z, yaw: -HALF }); if (b3 && b1 && Math.hypot(b3.x - b1.x, b3.z - b1.z) > 9) ctx.bmps[1].push({ x: b3.x, z: b3.z, yaw: HALF });
        ctx.ensureCap('A', -40, -40, 9, 'Западный квартал');
        ctx.ensureCap('B', 0, 0, 9, 'Центральный узел');
        ctx.ensureCap('C', 40, 40, 9, 'Восточный блокпост');
        ctx.ensureCap('D', -40, 40, 9, 'Южные склады');
        ctx.ensureCap('E', 40, -40, 9, 'Северные гаражи');
        ctx.landmark('Промзона', 0, 125, 'ind');
        ctx.landmark('Частный сектор', 0, -125, 'rural');
      });
    }
  });

  // НОВАЯ КАРТА: «СТЕПНОЙ РУБЕЖ» — открытая местность, длинные прострелы и укрытия.
  Maps.reg('steppe', {
    name: 'Степной рубеж', half: 260, amp: 1.8, baseMat: MT.DIRT, palette: PAL,
    grassK: 0.22, dryGrass: 0.78, minReach: 0.5, caps: 5,
    plan(ctx) {
      const H = ctx.half, OC = Maps.OC, rng = ctx.rng.fork(731);
      // Центральная грунтовая магистраль и две поперечные дороги.
      ctx.road('x', 0, 16, 'dirt', -H, H, { walk: 3 });
      ctx.road('z', -92, 11, 'dirt', -H, H, { walk: 2 });
      ctx.road('z', 92, 11, 'dirt', -H, H, { walk: 2 });
      // Воронки и небольшие укрытия вдоль маршрутов.
      for (let i = 0; i < 26; i++) {
        const x = rng.range(-205, 205), z = rng.range(-205, 205);
        if (Math.abs(x) < 18 || Math.abs(z + 92) < 14 || Math.abs(z - 92) < 14) continue;
        ctx.crater(x, z, rng.range(2.2, 5.2), rng.range(0.6, 1.4));
      }
      ctx.later(() => {
        for (let i = 0; i < 52; i++) {
          const x = rng.range(-225, 225), z = rng.range(-225, 225);
          if (Math.abs(x) < 17 || Math.abs(z + 92) < 13 || Math.abs(z - 92) < 13) continue;
          const kind = rng.pick(['concBlock', 'crate', 'barrel', 'rubbleM', 'tires']);
          ctx.put(kind, x, z, rng.range(0, Math.PI * 2), { mask: OC.ROAD | OC.BLD });
        }
        for (let i = 0; i < 18; i++) {
          const x = rng.range(-235, 235), z = rng.range(-235, 235);
          if (Math.abs(x) < 22 || Math.abs(z) < 22) continue;
          ctx.tree(rng.pick(['treeDead', 'treeBirch']), x, z, rng.range(0.7, 1.3));
        }
        ctx.autoSpawns(0, [-H + 28, -58, -H + 78, 58], 18, 5, -HALF);
        ctx.autoSpawns(1, [H - 78, -58, H - 28, 58], 18, 5, HALF);
        ctx.base(0, 'База СИНИХ', -H + 52, 0, 25);
        ctx.base(1, 'База КРАСНЫХ', H - 52, 0, 25);
        ctx.ensureCap('A', -105, -92, 10, 'Западная высота');
        ctx.ensureCap('B', 0, 0, 11, 'Перекрёсток');
        ctx.ensureCap('C', 105, 92, 10, 'Восточная высота');
        ctx.ensureCap('D', -92, 105, 9, 'Северный опорник');
        ctx.ensureCap('E', 92, -105, 9, 'Южный опорник');
        ctx.landmark('Сухое русло', 0, 175, 'rural');
        ctx.landmark('Разбитая колонна', 155, 0, 'ind');
      });
    }
  });


  // НОВАЯ КАРТА: «ПОСАДКА» — военный аэродром с ВПП, рулёжными дорожками и ангарами.
  Maps.reg('landing', {
  name: 'Гостомельский аэропорт',
  half: 360,
  amp: 0.4,
  baseMat: MT.GRASS,
  palette: {
    grassD: 0x4a5a3c, grassL: 0x6b7c52, dirt: 0x6a604e, dry: 0x827c66,
    dryK: 0.25, dirtK: 0.30, dirtRoad: 0x58544a, asphalt: 0x363a3e,
    found: 0x6a6660, walk: 0x888480, skirt: 0x3c4834, mini: 0x4e5e42
  },
  grassK: 0.22, dryGrass: 0.22, minReach: 0.5, caps: 5,
  plan(ctx) {
    const H = ctx.half, OC = Maps.OC, rng = ctx.rng.fork(20261208);

    // === ГЛАВНАЯ ВПП (как на аэрофото) ===
    ctx.road('x', 0, 52, 'asphalt', -H + 20, H - 20, { lines: true, walk: 5 });

    // Параллельные рулёжки
    ctx.road('x', -110, 18, 'asphalt', -H + 50, H - 50, { lines: true, walk: 2.4 });
    ctx.road('x', 120, 36, 'asphalt', -200, 200, { walk: 2.8 });   // перрон
    ctx.road('x', 165, 22, 'asphalt', -140, 140, { walk: 2.0 });

    // Поперечные съезды
    for (const x of [-220, -110, 0, 110, 220]) {
      ctx.road('z', x, 16, 'asphalt', -130, 180, { lines: true, walk: 2.0 });
    }

    // === АНГАРЫ (кластер как на фото) ===
    const hangars = [
      // большие арочные (где стояла Мрия)
      { x0: -160, z0: 180, w: 58, d: 38 },
      { x0: -70,  z0: 185, w: 54, d: 36 },
      { x0: 30,   z0: 180, w: 58, d: 38 },
      { x0: 120,  z0: 185, w: 50, d: 34 },
      // второй ряд
      { x0: -120, z0: 240, w: 42, d: 28 },
      { x0: -20,  z0: 245, w: 40, d: 26 },
      { x0: 80,   z0: 240, w: 42, d: 28 },
      // мелкие ТЭЧ
      { x0: -250, z0: 140, w: 32, d: 24 },
      { x0: 200,  z0: 140, w: 32, d: 24 },
      { x0: -250, z0: 190, w: 28, d: 20 },
      { x0: 210,  z0: 195, w: 28, d: 20 }
    ];
    for (const h of hangars) {
      ctx.building({
        kind: 'hall', x0: h.x0, z0: h.z0, w: h.w, d: h.d, floors: 1, open: true,
        style: {
          wall: rng.pick(['panel', 'metal']),
          wallCol: rng.pick([0xb0b4aa, 0xa4a89e, 0xb8bab0, 0x9ea29a]),
          roof: 'gable', roofCol: rng.pick([0x464e54, 0x3c444a, 0x525a60])
        },
        ruin: rng.range(0, 1) < 0.6 ? 1 : 0,
        furn: 0.2
      });
    }

    // КДП
    ctx.building({
      kind: 'block', x0: -30, z0: 265, w: 20, d: 16, floors: 3,
      style: { wall: 'panel', wallCol: 0x9a9e96, roof: 'flat', roofCol: 0x3a4046 },
      ruin: 0.45, furn: 0.15
    });

    // Разрушенные здания по краям
    for (const b of [
      { x0: -280, z0: 80, w: 18, d: 14 }, { x0: 250, z0: 90, w: 16, d: 12 },
      { x0: -200, z0: -80, w: 14, d: 12 }, { x0: 180, z0: -70, w: 15, d: 11 }
    ]) {
      ctx.building({
        kind: 'house1', x0: b.x0, z0: b.z0, w: b.w, d: b.d, floors: 1,
        style: { wall: 'brick', wallCol: 0x8a8070, roof: 'flat', roofCol: 0x3a3834 },
        ruin: 1, furn: 0.1
      });
    }

    ctx.later(() => {
      // === ОБЛОМКИ САМОЛЁТОВ (по фото) ===
      // Крупные wreck на перроне
      const planes = [
        { id: 'planeWreck', x: -140, z: 125, yaw: 0.7 },
        { id: 'planeWreck', x: -50,  z: 130, yaw: -0.4 },
        { id: 'planeWreck', x: 40,   z: 120, yaw: 0.5 },
        { id: 'planeWreck', x: 130,  z: 128, yaw: -0.6 },
        { id: 'planeWreck', x: -90,  z: 95,  yaw: 1.1 },
        { id: 'planeWreck', x: 80,   z: 90,  yaw: 0.2 }
      ];
      for (const p of planes) {
        ctx.put(p.id, p.x, p.z, p.yaw, { mask: OC.ROAD | OC.BLD });
      }

      // Техника
      for (const p of [[-170, 110], [-100, 115], [-20, 108], [50, 112], [140, 110], [190, 115],
                       [-160, 150], [100, 155]]) {
        ctx.put('truck', p[0], p[1], rng.range(-0.35, 0.35), { mask: OC.ROAD | OC.BLD });
      }

      // ЗРК С-350 «Витязь» (модель из GLB) на рулёжке и у баз + дополнительные объекты аэродрома
      for (const p of [[-60, -96, 1.57], [60, -96, 1.57], [-200, 40, 0.3], [200, -40, 3.3], [-300, -60, 1.2], [300, 70, 4.4]]) {
        ctx.put('sam350', p[0], p[1], p[2], { mask: OC.ROAD | OC.BLD });
      }
      for (let x = -260; x <= 260; x += 40) { ctx.put('lampPost', x, 34, 0, { mask: OC.BLD }); ctx.put('lampPost', x, -34, 3.14, { mask: OC.BLD }); }
      for (const p of [[-300, 30], [-300, -30], [300, 30], [300, -30], [-250, 60], [250, -60]]) {
        for (let k = 0; k < 4; k++) ctx.put('hedgehog', p[0] + k * 3.2, p[1], rng.range(0, 3), { mask: OC.ROAD | OC.BLD });
        for (let k = 0; k < 3; k++) ctx.put('sandbags', p[0] + k * 2.6 - 1, p[1] + 3, 0, { mask: OC.BLD });
      }
      for (let i = 0; i < 18; i++) ctx.put(rng.pick(['concBlock', 'jersey', 'barrelRed', 'pallets', 'dumpster']), rng.range(-300, 300), rng.pick([-80, 70, -140, 100]) + rng.range(-8, 8), rng.range(0, 6), { mask: OC.ROAD | OC.BLD });

      // Мешки вдоль края перрона
      for (let x = -180; x <= 180; x += 26) {
        ctx.put('sandbags', x, 150, 0, { mask: OC.ROAD | OC.BLD });
        ctx.put('sandbags', x, 80, 0, { mask: OC.ROAD | OC.BLD });
      }

      // Обломки и мусор на перроне
      for (let i = 0; i < 40; i++) {
        const x = rng.range(-180, 180), z = rng.range(70, 160);
        ctx.put(rng.pick(['debrisFlat', 'barrel', 'crate', 'rubbleS', 'rubbleM']), x, z, rng.range(0, 6), { mask: OC.ROAD | OC.BLD });
      }

      // Спавны
      ctx.autoSpawns(0, [-H + 35, -140, -H + 130, 140], 60, 3.0, -Math.PI / 2);
      ctx.autoSpawns(1, [H - 130, -140, H - 35, 140], 60, 3.0, Math.PI / 2);
      ctx.base(0, 'Западная авиабаза', -H + 70, 0, 40);
      ctx.base(1, 'Восточная авиабаза', H - 70, 0, 40);

      ctx.ensureCap('A', -210, -50, 14, 'Западная рулёжка');
      ctx.ensureCap('B', -50, 140, 14, 'Перрон / ангары');
      ctx.ensureCap('C', 0, 0, 16, 'Центр ВПП');
      ctx.ensureCap('D', 100, 140, 14, 'Стоянка Мрии');
      ctx.ensureCap('E', 220, 50, 14, 'Восточная площадка');

      ctx.landmark('КДП', -20, 270, 'ind');
      ctx.landmark('Ангары', -30, 190, 'ind');
      ctx.landmark('ВПП', 0, 0, 'zone');
      ctx.landmark('Перрон', 0, 120, 'zone');
      ctx.landmark('Обломки Мрии', -70, 185, 'ind');
    });
  }
});

Maps.reg('forest', {
  name: 'Посадка',
  half: 240,
  amp: 2.5,
  baseMat: MT.DIRT,
  palette: {
    grassD: 0x221e16, grassL: 0x3c362e, dirt: 0x322c24, dry: 0x4c4538,
    dryK: 0.80, dirtK: 0.95, dirtRoad: 0x3c352e, asphalt: 0x3a3a36,
    found: 0x5a564c, walk: 0x6a665c, skirt: 0x18140e, mini: 0x322c24
  },
  grassK: 0.04, dryGrass: 0.82, minReach: 0.36, caps: 5,
  plan(ctx) {
    const H = ctx.half, OC = Maps.OC, rng = ctx.rng.fork(20261209);

    // Узкие просеки
    ctx.road('x', 0, 6.5, 'dirt', -H + 16, H - 16, { walk: 1.3 });
    ctx.road('z', -52, 5, 'dirt', -H + 26, H - 26, { walk: 1.1 });
    ctx.road('z', 58, 5, 'dirt', -H + 26, H - 26, { walk: 1.1 });
    ctx.road('x', -92, 4.5, 'dirt', -H + 42, H - 42, { walk: 0.85 });
    ctx.road('x', 98, 4.5, 'dirt', -H + 42, H - 42, { walk: 0.85 });

    // СУПЕР ГУСТОЙ ЛЕС
    for (let i = 0; i < 2000; i++) {
      const x = rng.range(-233, 233), z = rng.range(-233, 233);
      if (Math.abs(z) < 4.0) continue;
      if (Math.abs(z + 52) < 3.6 || Math.abs(z - 58) < 3.6) continue;
      if (Math.abs(x + 92) < 3.4 || Math.abs(x - 98) < 3.4) continue;
      if (Math.abs(x) < 3.8) continue;
      const r = rng.range(0, 1);
      let kind = r < 0.48 ? 'treeDead' : r < 0.72 ? 'treeBirch' : r < 0.90 ? 'treePine' : 'treeOak';
      ctx.tree(kind, x, z, rng.range(0.8, 1.65));
    }
    for (let i = 0; i < 1100; i++) {
      const x = rng.range(-225, 225), z = rng.range(-225, 225);
      if (Math.abs(z) < 4.8 || Math.abs(x) < 4.3) continue;
      if (Math.abs(z + 52) < 4.2 || Math.abs(z - 58) < 4.2) continue;
      ctx.tree(rng.pick(['treeDead', 'treeBirch', 'treePine']), x, z, rng.range(0.45, 1.1));
    }
    for (let i = 0; i < 500; i++) {
      const x = rng.range(-215, 215), z = rng.range(-215, 215);
      if (Math.abs(z) < 5.2 || Math.abs(x) < 4.8) continue;
      ctx.tree(rng.pick(['treeDead', 'treeBirch']), x, z, rng.range(0.3, 0.75));
    }

    // Пни
    for (let i = 0; i < 100; i++) {
      const x = rng.range(-210, 210), z = rng.range(-210, 210);
      if (Math.abs(x) < 6 || Math.abs(z) < 5.5) continue;
      ctx.put('stump', x, z, rng.range(0, 6), { mask: OC.ROAD | OC.BLD, flag: OC.PROP });
    }

    // === БЛИНДАЖИ (укрытия) ===
    const bunkers = [
      [-40, 25], [-25, 40], [20, 35], [45, 15],
      [-60, -30], [-15, -45], [30, -35], [55, -20],
      [-90, 50], [85, -50], [-70, 80], [70, 70],
      [-110, -40], [100, 40], [-30, 90], [25, -85]
    ];
    for (const [bx, bz] of bunkers) {
      // имитация блиндажа: мешки + укрытие
      ctx.put('sandbags', bx, bz, 0, { mask: OC.ROAD | OC.BLD });
      ctx.put('sandbags', bx + 1.8, bz, 0, { mask: OC.ROAD | OC.BLD });
      ctx.put('sandbags', bx - 1.8, bz, 0, { mask: OC.ROAD | OC.BLD });
      ctx.put('sandbags', bx, bz + 1.6, Math.PI / 2, { mask: OC.ROAD | OC.BLD });
      if (rng.range(0,1) < 0.6) ctx.put('crate', bx + rng.range(-1,1), bz - 1.8, rng.range(0,1), { mask: OC.ROAD | OC.BLD });
    }

    // === ОКОПЫ (линии) ===
    const trenchLines = [
      // вдоль главной просеки
      [-35, 4.5], [-20, 4.5], [-5, 4.5], [10, 4.5], [25, 4.5], [40, 4.5],
      [-35, -4.5], [-20, -4.5], [-5, -4.5], [10, -4.5], [25, -4.5], [40, -4.5],
      // боковые
      [-55, 20], [-55, 35], [-55, 50], [-55, 65],
      [60, -20], [60, -35], [60, -50], [60, -65],
      // дополнительные
      [-80, 10], [-80, -15], [80, 15], [80, -10]
    ];
    for (const [tx, tz] of trenchLines) {
      ctx.put('sandbags', tx, tz, 0, { mask: OC.ROAD | OC.BLD });
      if (rng.range(0,1) < 0.7) {
        ctx.put('sandbags', tx + rng.range(-1.3,1.3), tz + rng.range(-1.0,1.0), rng.range(0,1), { mask: OC.ROAD | OC.BLD });
      }
    }

    // Брёвна / камни / подлесок
    for (let i = 0; i < 55; i++) {
      const x = rng.range(-200, 200), z = rng.range(-200, 200);
      if (Math.abs(x) < 7 || Math.abs(z) < 6) continue;
      ctx.put(rng.pick(['debrisFlat', 'concBlock', 'crate']), x, z, rng.range(0, Math.PI), { mask: OC.ROAD | OC.BLD });
    }
    for (let i = 0; i < 45; i++) {
      const x = rng.range(-205, 205), z = rng.range(-205, 205);
      if (Math.abs(x) < 6.5 || Math.abs(z) < 6) continue;
      ctx.put(rng.pick(['concBlock', 'rubbleS', 'rubbleM', 'hedgehog']), x, z, rng.range(0, 6), { mask: OC.ROAD | OC.BLD });
    }
    for (let i = 0; i < 110; i++) {
      const x = rng.range(-215, 215), z = rng.range(-215, 215);
      if (Math.abs(x) < 5 || Math.abs(z) < 4.5) continue;
      const roll = rng.range(0, 1);
      if (roll < 0.35) ctx.put('debrisFlat', x, z, rng.range(0, 6), { mask: OC.ROAD | OC.BLD });
      else if (roll < 0.55) ctx.put('barrel', x, z, rng.range(0, 6), { mask: OC.ROAD | OC.BLD });
      else if (roll < 0.75) ctx.put('crate', x, z, rng.range(0, 6), { mask: OC.ROAD | OC.BLD });
      else ctx.put(rng.pick(['tires', 'rubbleS']), x, z, rng.range(0, 6), { mask: OC.ROAD | OC.BLD });
    }

    // Воронки
    for (let i = 0; i < 28; i++) {
      const x = rng.range(-185, 185), z = rng.range(-185, 185);
      if (Math.abs(x) < 8 || Math.abs(z) < 7) continue;
      ctx.crater(x, z, rng.range(1.2, 2.9), rng.range(0.3, 0.85));
    }

    // Руины
    const ruins = [
      { x0: -145, z0: 95, w: 13, d: 9 }, { x0: -115, z0: 105, w: 11, d: 8 },
      { x0: 95, z0: -125, w: 12, d: 9 }, { x0: 125, z0: -115, w: 10, d: 8 },
      { x0: -35, z0: -135, w: 14, d: 10 }, { x0: 25, z0: 120, w: 11, d: 8 }
    ];
    for (const r of ruins) {
      ctx.building({ kind: 'house1', x0: r.x0, z0: r.z0, w: r.w, d: r.d, floors: 1,
        style: { wall: 'brick', wallCol: 0x6a6258, roof: 'flat', roofCol: 0x3a3834 }, ruin: 1, furn: 0.1 });
    }

    ctx.later(() => {
      for (const p of [[-55, 35], [50, -40], [-95, -55], [100, 45], [-25, 95], [35, -100], [-120, 20], [80, -70]]) {
        ctx.put('carWreck', p[0], p[1], rng.range(0, 6), { mask: OC.ROAD | OC.BLD });
      }
      for (const p of [[-70, 60], [60, -55], [-30, -90]]) {
        ctx.put('truck', p[0], p[1], rng.range(-0.4, 0.4), { mask: OC.ROAD | OC.BLD });
      }
      ctx.autoSpawns(0, [-H + 24, -80, -H + 70, 80], 42, 2.4, -Math.PI / 2);
      ctx.autoSpawns(1, [H - 70, -80, H - 24, 80], 42, 2.4, Math.PI / 2);
      ctx.base(0, 'Западная посадка', -H + 50, 0, 22);
      ctx.base(1, 'Восточная посадка', H - 50, 0, 22);
      ctx.ensureCap('A', -92, -55, 8, 'Западная просека');
      ctx.ensureCap('B', -28, 68, 8, 'Северные руины');
      ctx.ensureCap('C', 0, 0, 8, 'Центр');
      ctx.ensureCap('D', 38, -68, 8, 'Южный перекрёсток');
      ctx.ensureCap('E', 82, 16, 8, 'Восточная поляна');
      ctx.landmark('Супер густой лес', 0, 155, 'rural');
      ctx.landmark('Блиндажи', 0, 20, 'zone');
      ctx.landmark('Окопы', 0, 6, 'zone');
      ctx.landmark('Руины', -130, 100, 'ind');
    });
  }
});


  // НОВАЯ КАРТА: «БУЧА»
  Maps.reg('bucha', {
    name: 'Буча', half: 240, amp: 1.4, baseMat: MT.ASPHALT,
    palette: { grassD: 0x3d4a36, grassL: 0x5a6b48, dirt: 0x6a5e4a, dry: 0x7a7460, dryK: 0.15, dirtK: 0.45, dirtRoad: 0x5c5448, asphalt: 0x3e4246, found: 0x6e6a60, walk: 0x8a8680, skirt: 0x3a4234, mini: 0x4a5440 },
    grassK: 0.35, dryGrass: 0.18, minReach: 0.45, caps: 5,
    plan(ctx) {
      const H = ctx.half, OC = Maps.OC, rng = ctx.rng.fork(9104);
      // Главные улицы и перекрёстки
      ctx.road('x', 0, 14, 'asphalt', -H + 10, H - 10, { lines: true, walk: 2.2 });
      ctx.road('z', 0, 12, 'asphalt', -H + 10, H - 10, { lines: true, walk: 2 });
      ctx.road('x', -90, 9, 'asphalt', -H + 20, H - 20, { walk: 1.6 });
      ctx.road('x', 90, 9, 'asphalt', -H + 20, H - 20, { walk: 1.6 });
      ctx.road('z', -120, 8, 'asphalt', -H + 25, H - 25, { walk: 1.4 });
      ctx.road('z', 120, 8, 'asphalt', -H + 25, H - 25, { walk: 1.4 });
      // Многоэтажки и блоки
      const blocks = [
        // СЗ квартал
        { x0: -185, z0: 35, w: 26, d: 16, fl: 5 }, { x0: -185, z0: 60, w: 24, d: 14, fl: 9 },
        { x0: -185, z0: 85, w: 22, d: 16, fl: 5 }, { x0: -150, z0: 40, w: 22, d: 18, fl: 5 },
        { x0: -150, z0: 70, w: 20, d: 16, fl: 9 }, { x0: -115, z0: 45, w: 24, d: 16, fl: 4 },
        { x0: -115, z0: 75, w: 22, d: 14, fl: 5 }, { x0: -80, z0: 40, w: 22, d: 16, fl: 5 },
        { x0: -80, z0: 70, w: 20, d: 18, fl: 9 },
        // СВ квартал
        { x0: 55, z0: 35, w: 24, d: 16, fl: 5 }, { x0: 55, z0: 60, w: 22, d: 14, fl: 4 },
        { x0: 55, z0: 85, w: 24, d: 16, fl: 5 }, { x0: 90, z0: 40, w: 26, d: 18, fl: 9 },
        { x0: 90, z0: 70, w: 24, d: 16, fl: 5 }, { x0: 125, z0: 35, w: 22, d: 16, fl: 5 },
        { x0: 125, z0: 65, w: 26, d: 18, fl: 9 }, { x0: 160, z0: 45, w: 22, d: 16, fl: 4 },
        { x0: 160, z0: 75, w: 20, d: 14, fl: 5 },
        // ЮЗ квартал
        { x0: -185, z0: -110, w: 28, d: 16, fl: 5 }, { x0: -185, z0: -85, w: 24, d: 14, fl: 4 },
        { x0: -150, z0: -115, w: 26, d: 18, fl: 9 }, { x0: -150, z0: -85, w: 22, d: 16, fl: 5 },
        { x0: -115, z0: -110, w: 24, d: 16, fl: 5 }, { x0: -115, z0: -80, w: 20, d: 14, fl: 4 },
        { x0: -80, z0: -115, w: 22, d: 16, fl: 5 }, { x0: -80, z0: -85, w: 24, d: 18, fl: 9 },
        // ЮВ квартал
        { x0: 55, z0: -110, w: 26, d: 16, fl: 5 }, { x0: 55, z0: -80, w: 22, d: 14, fl: 4 },
        { x0: 90, z0: -115, w: 28, d: 18, fl: 9 }, { x0: 90, z0: -85, w: 24, d: 16, fl: 5 },
        { x0: 125, z0: -110, w: 24, d: 16, fl: 5 }, { x0: 125, z0: -80, w: 22, d: 14, fl: 4 },
        { x0: 160, z0: -115, w: 22, d: 16, fl: 5 }, { x0: 160, z0: -85, w: 24, d: 18, fl: 9 },
        // Центр / вдоль главной
        { x0: -45, z0: 100, w: 20, d: 14, fl: 3 }, { x0: -15, z0: 105, w: 18, d: 12, fl: 4 },
        { x0: 15, z0: 100, w: 20, d: 14, fl: 3 }, { x0: -40, z0: -130, w: 18, d: 14, fl: 3 },
        { x0: 10, z0: -135, w: 20, d: 12, fl: 4 }, { x0: 40, z0: -128, w: 18, d: 14, fl: 3 },
        // Магазины / одноэтажные павильоны
        { x0: -50, z0: 20, w: 16, d: 10, fl: 1 }, { x0: 30, z0: 22, w: 14, d: 10, fl: 1 },
        { x0: -50, z0: -35, w: 16, d: 10, fl: 1 }, { x0: 30, z0: -32, w: 14, d: 10, fl: 1 }
      ];
      for (const b of blocks) {
        ctx.building({ kind: 'block', x0: b.x0, z0: b.z0, w: b.w, d: b.d, floors: b.fl,
          style: { wall: rng.pick(['plaster', 'panel', 'brick']), wallCol: rng.pick([0xc2c0b6, 0xb8b6ac, 0xa8a69c, 0x9e9c92]), roof: 'flat', roofCol: 0x4e5458 },
          ruin: rng.range(0, 1) < 0.35 ? 1 : 0, furn: 0.35 });
      }
      // Частный сектор / дворы
      const houses = [
        // западный частный сектор
        [-205, -50], [-205, -25], [-205, 0], [-205, 25], [-205, 50],
        [-175, -45], [-175, -20], [-175, 5], [-175, 30],
        [-145, -55], [-145, -30],
        // восточный частный сектор
        [175, -50], [175, -25], [175, 0], [175, 25], [175, 50],
        [195, -40], [195, -15], [195, 10], [195, 35],
        [155, -55], [155, 40],
        // север / юг
        [-70, 145], [-40, 150], [-10, 145], [20, 150], [50, 145], [80, 150],
        [-70, -165], [-40, -160], [-10, -165], [20, -160], [50, -165], [80, -160],
        // дворы у многоэтажек
        [-160, 100], [-100, 100], [100, 100], [155, 100],
        [-160, -130], [-100, -130], [100, -130], [155, -130]
      ];
      for (const [hx, hz] of houses) {
        ctx.building({ kind: 'house1', x0: hx, z0: hz, w: rng.range(8, 12), d: rng.range(7, 10), floors: 1,
          style: { wall: 'brick', wallCol: rng.pick([0x9a8f7e, 0x8e8578, 0xa39888]), roof: 'gable', roofCol: 0x4a5048 },
          ruin: rng.range(0, 1) < 0.25 ? 1 : 0, furn: 0.25 });
        // заборы дворов
        const fw = 14, fd = 12;
        ctx.fence('fenceWood', hx - 2, hz - 2, hx + fw, hz - 2, { skip: 0.12, rng });
        ctx.fence('fenceWood', hx - 2, hz + fd, hx + fw, hz + fd, { skip: 0.12, rng });
      }
      // Укрытия, завалы, машины
      for (let i = 0; i < 36; i++) {
        const x = rng.range(-210, 210), z = rng.range(-210, 210);
        if (Math.abs(x) < 10 || Math.abs(z) < 9) continue;
        if (i % 4 === 0) ctx.crater(x, z, rng.range(1.6, 3.5), rng.range(0.4, 0.95));
        else ctx.put(rng.pick(['sandbags', 'concBlock', 'crate', 'barrel', 'hedgehog', 'truck', 'car']), x, z, rng.range(0, Math.PI * 2), { mask: OC.ROAD | OC.BLD });
      }
      // Деревья во дворах
      for (let i = 0; i < 40; i++) {
        const x = rng.range(-200, 200), z = rng.range(-200, 200);
        if (Math.abs(x) < 16 || Math.abs(z) < 14) continue;
        ctx.tree(rng.pick(['treeBirch', 'treeOak', 'treePine']), x, z, rng.range(0.7, 1.2));
      }
      ctx.later(() => {
        ctx.autoSpawns(0, [-H + 16, -80, -H + 70, 80], 48, 2.6, -HALF);
        ctx.autoSpawns(1, [H - 70, -80, H - 16, 80], 48, 2.6, HALF);
        ctx.base(0, 'Западный квартал', -H + 42, 0, 26);
        ctx.base(1, 'Восточный квартал', H - 42, 0, 26);
        const spot = (x, z, r, tries) => {
          for (let i = 0; i < (tries || 12); i++) {
            const a = Math.random() * Math.PI * 2, d = Math.random() * r;
            const px = x + Math.cos(a) * d, pz = z + Math.sin(a) * d;
            if (ctx.freeC(px, pz, 3.2, Maps.OC.BLD | Maps.OC.FENCE | Maps.OC.PROP | Maps.OC.TREE | Maps.OC.ROAD)) return { x: px, z: pz };
          }
          return null;
        };
        const b0 = spot(-H + 32, 0, 4.0, 10), b1 = spot(H - 32, 0, 4.0, 10);
        if (b0) ctx.bmps[0].push({ x: b0.x, z: b0.z, yaw: -HALF });
        if (b1) ctx.bmps[1].push({ x: b1.x, z: b1.z, yaw: HALF });
        ctx.ensureCap('A', -100, -70, 10, 'Западный двор');
        ctx.ensureCap('B', -50, 70, 10, 'Северный переулок');
        ctx.ensureCap('C', 0, 0, 11, 'Центральная площадь');
        ctx.ensureCap('D', 55, -70, 10, 'Южный квартал');
        ctx.ensureCap('E', 105, 70, 10, 'Восточные дворы');
        ctx.landmark('Многоэтажки', -150, 60, 'urban');
        ctx.landmark('Частный сектор', 180, -30, 'rural');
      });
    }
  });

})();

