import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => {
    const t = s.trim();
    if (t === '0' || t === '') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [], cols = [];
  for (let y = 0; y < H; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < W; x++) cols.push(clue(lines[1 + H + x]));
  return { W, H, rows, cols };
}
const MAXN = 70, MAXK = 40, STRIDE = MAXK + 1;
class FD {
  constructor() {
    this.f = new Uint8Array((MAXN + 1) * STRIDE);
    this.g = new Uint8Array((MAXN + 1) * STRIDE);
    this.badFill = new Int32Array(MAXN + 1);
    this.diff = new Int32Array(MAXN + 1);
    this.fill = new Uint8Array(MAXN);
    this.empty = new Uint8Array(MAXN);
  }
  solve(cells, clue) {
    const n = cells.length, k = clue.length;
    const { f, g, badFill, diff, fill, empty } = this;
    const S = STRIDE;
    for (let i = 0; i < n; i++) badFill[i + 1] = badFill[i] + (cells[i] === -1 ? 1 : 0);
    f[0] = 1;
    for (let j = 1; j <= k; j++) f[j] = 0;
    for (let i = 1; i <= n; i++) {
      const canE = cells[i - 1] !== 1;
      const rowI = i * S, rowIm1 = (i - 1) * S;
      for (let j = 0; j <= k; j++) {
        let v = 0;
        if (canE && f[rowIm1 + j]) v = 1;
        else if (j > 0) {
          const s = i - clue[j - 1];
          if (s >= 0 && badFill[i] - badFill[s] === 0 &&
              (s === 0 ? j - 1 === 0 : (cells[s - 1] !== 1 && f[(s - 1) * S + j - 1] === 1))) v = 1;
        }
        f[rowI + j] = v;
      }
    }
    if (!f[n * S + k]) return false;
    g[n * S + k] = 1;
    for (let j = 0; j < k; j++) g[n * S + j] = 0;
    for (let i = n - 1; i >= 0; i--) {
      const canE = cells[i] !== 1;
      const rowI = i * S, rowIp1 = (i + 1) * S;
      for (let j = k; j >= 0; j--) {
        let v = 0;
        if (canE && g[rowIp1 + j]) v = 1;
        else if (j < k) {
          const e = i + clue[j];
          if (e <= n && badFill[e] - badFill[i] === 0 &&
              (e === n ? j + 1 === k : (cells[e] !== 1 && g[(e + 1) * S + j + 1] === 1))) v = 1;
        }
        g[rowI + j] = v;
      }
    }
    for (let i = 0; i <= n; i++) diff[i] = 0;
    for (let i = 0; i < n; i++) {
      let e = 0;
      if (cells[i] !== 1) {
        const rowI = i * S, rowIp1 = (i + 1) * S;
        for (let j = 0; j <= k; j++) if (f[rowI + j] && g[rowIp1 + j]) { e = 1; break; }
      }
      empty[i] = e;
    }
    for (let b = 0; b < k; b++) {
      const L = clue[b];
      for (let s = 0; s + L <= n; s++) {
        const e = s + L;
        if (badFill[e] - badFill[s] !== 0) continue;
        const pre = s === 0 ? b === 0 : (cells[s - 1] !== 1 && f[(s - 1) * S + b] === 1);
        if (!pre) continue;
        const post = e === n ? b + 1 === k : (cells[e] !== 1 && g[(e + 1) * S + b + 1] === 1);
        if (!post) continue;
        diff[s]++; diff[e]--;
      }
    }
    let run = 0;
    for (let i = 0; i < n; i++) { run += diff[i]; fill[i] = run > 0 ? 1 : 0; }
    return true;
  }
}
class EX {
  constructor(puzzle, workBudget) {
    this.W = puzzle.W; this.H = puzzle.H;
    this.rows = puzzle.rows; this.cols = puzzle.cols;
    this.grid = new Int8Array(this.W * this.H);
    this.work = 0;
    this.workBudget = workBudget;
    this.exhausted = false;
    this.trail = [];
    this.dp = new FD();
    this.view = new Int8Array(Math.max(this.W, this.H));
    this.lines = [];
    for (let y = 0; y < this.H; y++) {
      const idx = []; for (let x = 0; x < this.W; x++) idx.push(y * this.W + x);
      this.lines.push({ idx, clue: this.rows[y] });
    }
    for (let x = 0; x < this.W; x++) {
      const idx = []; for (let y = 0; y < this.H; y++) idx.push(y * this.W + x);
      this.lines.push({ idx, clue: this.cols[x] });
    }
    this.stamp = new Int8Array(this.W * this.H);
    this.queue = [];
    this.inQ = new Uint8Array(this.W + this.H);
  }
  setCell(cell, v) {
    if (this.grid[cell] === 0) { this.grid[cell] = v; this.trail.push(cell); }
  }
  undoTo(mark) {
    while (this.trail.length > mark) this.grid[this.trail.pop()] = 0;
  }
  propagate(dirty) {
    const { queue, inQ, view, dp } = this;
    queue.length = 0;
    inQ.fill(0);
    for (const li of dirty) { if (!inQ[li]) { queue.push(li); inQ[li] = 1; } }
    while (queue.length) {
      const li = queue.pop(); inQ[li] = 0;
      const { idx, clue } = this.lines[li];
      const n = idx.length;
      let hasUnknown = false;
      for (let t = 0; t < n; t++) { const v = this.grid[idx[t]]; view[t] = v; if (v === 0) hasUnknown = true; }
      if (!hasUnknown) {
        let b = 0, run = 0, bad = false;
        for (let t = 0; t < n; t++) {
          if (view[t] === 1) run++;
          else if (run) { if (clue[b++] !== run) { bad = true; break; } run = 0; }
        }
        if (!bad && run && clue[b++] !== run) bad = true;
        if (!bad && b !== clue.length) bad = true;
        if (bad) return 'contra';
        continue;
      }
      if (++this.work > this.workBudget) { this.exhausted = true; return 'ok'; }
      if (!dp.solve(view.subarray(0, n), clue)) return 'contra';
      const { fill, empty } = dp;
      for (let t = 0; t < n; t++) {
        if (view[t] !== 0) continue;
        const canF = fill[t] === 1, canE = empty[t] === 1;
        if (canF && canE) continue;
        if (!canF && !canE) return 'contra';
        const cell = idx[t];
        this.setCell(cell, canF ? 1 : -1);
        const cross = li < this.H ? this.H + (cell % this.W) : (cell / this.W) | 0;
        if (!inQ[cross]) { queue.push(cross); inQ[cross] = 1; }
      }
    }
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === 0) return 'ok';
    return 'solved';
  }
  trial(cell, v) {
    const mark = this.trail.length;
    this.setCell(cell, v);
    const row = (cell / this.W) | 0, col = this.H + (cell % this.W);
    const status = this.propagate([row, col]);
    if (status === 'contra' || this.exhausted) {
      this.undoTo(mark);
      return { status: this.exhausted ? 'ok' : 'contra', sets: null };
    }
    const sets = [];
    for (let i = mark; i < this.trail.length; i++) {
      const c = this.trail[i];
      sets.push(c, this.grid[c]);
    }
    const solved = status === 'solved';
    this.undoTo(mark);
    return { status: solved ? 'solved' : 'ok', sets };
  }
  applyPairs(pairs) {
    const dirty = [];
    const seen = new Uint8Array(this.W + this.H);
    for (let i = 0; i < pairs.length; i += 2) {
      const cell = pairs[i];
      this.setCell(cell, pairs[i + 1]);
      const r = (cell / this.W) | 0, c = this.H + (cell % this.W);
      if (!seen[r]) { seen[r] = 1; dirty.push(r); }
      if (!seen[c]) { seen[c] = 1; dirty.push(c); }
    }
    return this.propagate(dirty);
  }
  probe() {
    let r = this.propagate(this.lines.map((_, i) => i));
    if (r !== 'ok' || this.exhausted) return r;
    const { stamp } = this;
    for (let pass = 0; pass < 100; pass++) {
      let moved = false;
      for (let cell = 0; cell < this.grid.length; cell++) {
        if (this.grid[cell] !== 0) continue;
        const a = this.trial(cell, 1);
        if (this.exhausted) return 'ok';
        if (a.status === 'solved') { const s = this.applyPairs(a.sets); return s === 'ok' ? 'solved' : s; }
        const b = this.trial(cell, -1);
        if (this.exhausted) return 'ok';
        if (b.status === 'solved' && a.status === 'contra') { const s = this.applyPairs(b.sets); return s === 'ok' ? 'solved' : s; }
        if (a.status === 'contra' && b.status === 'contra') return 'contra';
        if (a.status === 'contra') {
          const s = this.applyPairs(b.sets);
          if (s !== 'ok') return s;
          moved = true;
        } else if (b.status === 'contra') {
          const s = this.applyPairs(a.sets);
          if (s !== 'ok') return s;
          moved = true;
        } else if (a.sets && b.sets) {
          for (let i = 0; i < a.sets.length; i += 2) stamp[a.sets[i]] = a.sets[i + 1];
          let agree = null;
          for (let i = 0; i < b.sets.length; i += 2) {
            const c = b.sets[i];
            if (stamp[c] === b.sets[i + 1] && this.grid[c] === 0) {
              if (!agree) agree = [];
              agree.push(c, b.sets[i + 1]);
            }
          }
          for (let i = 0; i < a.sets.length; i += 2) stamp[a.sets[i]] = 0;
          if (agree) {
            const s = this.applyPairs(agree);
            if (s !== 'ok') return s;
            moved = true;
          }
        }
        if (this.exhausted) return 'ok';
      }
      if (!moved) return 'ok';
      let any = false;
      for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === 0) { any = true; break; }
      if (!any) return 'solved';
    }
    return 'ok';
  }
  branchCell() {
    let best = -1, bestCount = Infinity;
    for (let li = 0; li < this.lines.length; li++) {
      const { idx } = this.lines[li];
      let n = 0, first = -1;
      for (let t = 0; t < idx.length; t++) {
        if (this.grid[idx[t]] === 0) { n++; if (first < 0) first = idx[t]; }
      }
      if (n > 0 && n < bestCount) { bestCount = n; best = first; if (n === 1) break; }
    }
    return best;
  }
  dfs() {
    const r = this.probe();
    if (r !== 'ok' || this.exhausted) return r === 'solved';
    const cell = this.branchCell();
    if (cell < 0) return true;
    const row = (cell / this.W) | 0, col = this.H + (cell % this.W);
    for (const v of [1, -1]) {
      const mark = this.trail.length;
      this.setCell(cell, v);
      const s = this.propagate([row, col]);
      if (s === 'solved') return true;
      if (s === 'ok' && !this.exhausted && this.dfs()) return true;
      this.undoTo(mark);
      if (this.exhausted) return false;
    }
    return false;
  }
  search() { return this.dfs(); }
  text() {
    const out = [];
    for (let y = 0; y < this.H; y++) {
      let row = '';
      for (let x = 0; x < this.W; x++) row += this.grid[y * this.W + x] === 1 ? '#' : '.';
      out.push(row);
    }
    return out.join('\n') + '\n';
  }
}
function lineDistance(bits, clue) {
  const n = bits.length, k = clue.length;
  const zeroPref = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) zeroPref[i + 1] = zeroPref[i] + (bits[i] === 0 ? 1 : 0);
  const INF = 1e9;
  const S = k + 1;
  const F = new Int32Array((n + 1) * S).fill(INF);
  F[0] = 0;
  for (let i = 1; i <= n; i++) {
    const rowI = i * S, rowIm1 = (i - 1) * S;
    const emptyCost = bits[i - 1] === 1 ? 1 : 0;
    for (let j = 0; j <= k; j++) {
      let best = INF;
      if (F[rowIm1 + j] < INF) best = F[rowIm1 + j] + emptyCost;
      if (j > 0) {
        const L = clue[j - 1];
        const s = i - L;
        if (s >= 0) {
          const fillCost = zeroPref[i] - zeroPref[s];
          if (s === 0) {
            if (j - 1 === 0 && F[0] < INF) best = Math.min(best, F[0] + fillCost);
          } else if (F[(s - 1) * S + j - 1] < INF) {
            const sepCost = bits[s - 1] === 1 ? 1 : 0;
            best = Math.min(best, F[(s - 1) * S + j - 1] + sepCost + fillCost);
          }
        }
      }
      F[rowI + j] = best;
    }
  }
  return F[n * S + k];
}
function lineMarginalsC(clue, cost0, cost1) {
  const n = cost0.length, k = clue.length;
  const pref1 = new Float64Array(n + 1);
  for (let i = 0; i < n; i++) pref1[i + 1] = pref1[i] + cost1[i];
  const INF = Infinity;
  const S = k + 1;
  const F = new Float64Array((n + 1) * S).fill(INF);
  F[0] = 0;
  for (let i = 1; i <= n; i++) {
    const rowI = i * S, rowIm1 = (i - 1) * S;
    for (let j = 0; j <= k; j++) {
      let best = INF;
      if (F[rowIm1 + j] < INF) best = F[rowIm1 + j] + cost0[i - 1];
      if (j > 0) {
        const L = clue[j - 1], s = i - L;
        if (s >= 0) {
          const fc = pref1[i] - pref1[s];
          if (s === 0) { if (j - 1 === 0) best = Math.min(best, F[0] + fc); }
          else if (F[(s - 1) * S + j - 1] < INF) best = Math.min(best, F[(s - 1) * S + j - 1] + cost0[s - 1] + fc);
        }
      }
      F[rowI + j] = best;
    }
  }
  const Fp = new Float64Array((n + 1) * S).fill(INF);
  Fp[0] = 0;
  for (let i = 1; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      if (F[(i - 1) * S + j] < INF) Fp[i * S + j] = F[(i - 1) * S + j] + cost0[i - 1];
    }
  }
  const G = new Float64Array((n + 1) * S).fill(INF);
  G[n * S + k] = 0;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      let best = INF;
      if (G[(i + 1) * S + j] < INF) best = G[(i + 1) * S + j] + cost0[i];
      if (j < k) {
        const L = clue[j], e = i + L;
        if (e <= n) {
          const fc = pref1[e] - pref1[i];
          if (e === n) { if (j + 1 === k) best = Math.min(best, fc + G[n * S + k]); }
          else if (G[(e + 1) * S + j + 1] < INF) best = Math.min(best, fc + cost0[e] + G[(e + 1) * S + j + 1]);
        }
      }
      G[i * S + j] = best;
    }
  }
  const m0 = new Float64Array(n).fill(INF);
  const m1 = new Float64Array(n).fill(INF);
  for (let i = 0; i < n; i++) {
    let best = INF;
    for (let j = 0; j <= k; j++) {
      const a = F[i * S + j], b = G[(i + 1) * S + j];
      if (a < INF && b < INF) best = Math.min(best, a + cost0[i] + b);
    }
    m0[i] = best;
  }
  for (let b = 0; b < k; b++) {
    const L = clue[b];
    for (let s = 0; s + L <= n; s++) {
      const a = Fp[s * S + b];
      if (a >= INF) continue;
      const e = s + L;
      let tail;
      if (e === n) tail = G[n * S + b + 1];
      else tail = G[(e + 1) * S + b + 1] < INF ? cost0[e] + G[(e + 1) * S + b + 1] : INF;
      if (tail >= INF) continue;
      const val = a + (pref1[e] - pref1[s]) + tail;
      for (let i = s; i < e; i++) if (val < m1[i]) m1[i] = val;
    }
  }
  return { m0, m1 };
}
function mulberry32(seed) {
  let a = seed >>> 0;
  return () => {
    a |= 0; a = (a + 0x6D2B79F5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}
const CAP = 1e6;
class BP {
  constructor(puzzle, iterBudget, damping = 0.6, anchorW = 1, seedSalt = 0) {
    this.W = puzzle.W; this.H = puzzle.H;
    this.rows = puzzle.rows; this.cols = puzzle.cols;
    this.iterBudget = iterBudget;
    this.damping = damping;
    this.anchorW = anchorW;
    this.seedSalt = seedSalt;
    this.iters = 0;
    const N = this.W * this.H;
    this.rM0 = new Float64Array(N); this.rM1 = new Float64Array(N);
    this.cM0 = new Float64Array(N); this.cM1 = new Float64Array(N);
    this.bits = new Uint8Array(N);
    this.cost0 = new Float64Array(Math.max(this.W, this.H));
    this.cost1 = new Float64Array(Math.max(this.W, this.H));
    this.line = new Uint8Array(Math.max(this.W, this.H));
    this.cost = Infinity;
    this.bestCost = Infinity;
    this.bestBits = null;
  }
  seedFrom() {
    let h = 2166136261 >>> 0;
    const mix = (v) => { h ^= v; h = Math.imul(h, 16777619); };
    mix(this.W); mix(this.H);
    for (const clue of [...this.rows, ...this.cols]) { for (const v of clue) mix(v + 1); mix(0); }
    mix(this.seedSalt * 2654435761);
    return h >>> 0;
  }
  totalDistance() {
    const { W, H } = this;
    let total = 0;
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) this.line[x] = this.bits[y * W + x];
      total += lineDistance(this.line.subarray(0, W), this.rows[y]);
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) this.line[y] = this.bits[y * W + x];
      total += lineDistance(this.line.subarray(0, H), this.cols[x]);
    }
    return total;
  }
  updateRows(alpha) {
    const { W, H, anchorW } = this;
    for (let y = 0; y < H; y++) {
      const base = y * W;
      for (let x = 0; x < W; x++) {
        const i = base + x, cb = this.bits[i];
        this.cost0[x] = this.cM0[i] + (cb === 0 ? 0 : anchorW);
        this.cost1[x] = this.cM1[i] + (cb === 1 ? 0 : anchorW);
      }
      const { m0, m1 } = lineMarginalsC(this.rows[y], this.cost0.subarray(0, W), this.cost1.subarray(0, W));
      for (let x = 0; x < W; x++) {
        const i = base + x;
        let n0 = Math.min(m0[x], CAP) - this.cost0[x];
        let n1 = Math.min(m1[x], CAP) - this.cost1[x];
        const mn = Math.min(n0, n1);
        n0 -= mn; n1 -= mn;
        this.rM0[i] += alpha * (n0 - this.rM0[i]);
        this.rM1[i] += alpha * (n1 - this.rM1[i]);
      }
    }
  }
  updateCols(alpha) {
    const { W, H, anchorW } = this;
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) {
        const i = y * W + x, cb = this.bits[i];
        this.cost0[y] = this.rM0[i] + (cb === 0 ? 0 : anchorW);
        this.cost1[y] = this.rM1[i] + (cb === 1 ? 0 : anchorW);
      }
      const { m0, m1 } = lineMarginalsC(this.cols[x], this.cost0.subarray(0, H), this.cost1.subarray(0, H));
      for (let y = 0; y < H; y++) {
        const i = y * W + x;
        let n0 = Math.min(m0[y], CAP) - this.cost0[y];
        let n1 = Math.min(m1[y], CAP) - this.cost1[y];
        const mn = Math.min(n0, n1);
        n0 -= mn; n1 -= mn;
        this.cM0[i] += alpha * (n0 - this.cM0[i]);
        this.cM1[i] += alpha * (n1 - this.cM1[i]);
      }
    }
  }
  applyBeliefs() {
    const { W, H, anchorW } = this;
    for (let i = 0; i < W * H; i++) {
      const cb = this.bits[i];
      const s0 = (cb === 0 ? 0 : anchorW) + this.rM0[i] + this.cM0[i];
      const s1 = (cb === 1 ? 0 : anchorW) + this.rM1[i] + this.cM1[i];
      if (s1 < s0) this.bits[i] = 1;
      else if (s0 < s1) this.bits[i] = 0;
    }
  }
  resume(extraIters) {
    let n = 0;
    while (n < extraIters) {
      this.updateRows(this.damping);
      this.updateCols(this.damping);
      this.iters++; n++;
      this.applyBeliefs();
      this.cost = this.totalDistance();
      if (this.cost === 0) { this.bestCost = 0; this.bestBits = Uint8Array.from(this.bits); return true; }
      if (this.cost < this.bestCost) {
        this.bestCost = this.cost;
        this.bestBits = Uint8Array.from(this.bits);
      }
    }
    return this.bestCost === 0;
  }
  search(initBits = null) {
    const rand = mulberry32(this.seedFrom());
    if (initBits) {
      this.bits.set(initBits);
    } else {
      for (let y = 0; y < this.H; y++) {
        let sum = 0; for (const v of this.rows[y]) sum += v;
        for (let x = 0; x < this.W; x++) this.bits[y * this.W + x] = rand() < sum / this.W ? 1 : 0;
      }
    }
    this.cost = this.totalDistance();
    this.bestCost = this.cost;
    this.bestBits = Uint8Array.from(this.bits);
    if (this.cost === 0) return true;
    while (this.iters < this.iterBudget) {
      this.updateRows(this.damping);
      this.updateCols(this.damping);
      this.iters++;
      this.applyBeliefs();
      this.cost = this.totalDistance();
      if (this.cost === 0) { this.bestCost = 0; this.bestBits = Uint8Array.from(this.bits); return true; }
      if (this.cost < this.bestCost) {
        this.bestCost = this.cost;
        this.bestBits = Uint8Array.from(this.bits);
      }
    }
    return this.bestCost === 0;
  }
  text() {
    const src = this.bestBits ?? this.bits;
    const out = [];
    for (let y = 0; y < this.H; y++) {
      let row = '';
      for (let x = 0; x < this.W; x++) row += src[y * this.W + x] === 1 ? '#' : '.';
      out.push(row);
    }
    return out.join('\n') + '\n';
  }
}
function solveExact(puzzle, workBudget) {
  const s = new EX(puzzle, workBudget);
  const solved = s.search();
  return { text: s.text(), solved };
}
function repairAround(puzzle, gridBits, workBudget) {
  const { W, H } = puzzle;
  const line = new Uint8Array(Math.max(W, H));
  const badRow = new Uint8Array(H), badCol = new Uint8Array(W);
  let bad = 0;
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) line[x] = gridBits[y * W + x];
    if (lineDistance(line.subarray(0, W), puzzle.rows[y]) > 0) { badRow[y] = 1; bad++; }
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) line[y] = gridBits[y * W + x];
    if (lineDistance(line.subarray(0, H), puzzle.cols[x]) > 0) { badCol[x] = 1; bad++; }
  }
  if (bad === 0) return null;
  const s = new EX(puzzle, workBudget);
  const dirty = new Set();
  let free = 0;
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      if (badRow[y] || badCol[x]) { free++; continue; }
      const i = y * W + x;
      s.setCell(i, gridBits[i] === 1 ? 1 : -1);
      dirty.add(y); dirty.add(H + x);
    }
  }
  if (free > W * H * 0.6) return null;
  const r = s.propagate([...dirty]);
  if (r === 'solved') return { text: s.text(), solved: true };
  if (r === 'ok' && !s.exhausted && s.dfs()) return { text: s.text(), solved: true };
  return null;
}
const BIG_PORTFOLIO = [[0.8, 0], [0.8, 1], [0.6, 0], [0.75, 2], [0.8, 2], [0.6, 1]];
function solveBig(puzzle, pool) {
  let best = null;
  let spent = 0;
  const tryRepair = (bp) => {
    if (bp.bestCost > 30) return null;
    return repairAround(puzzle, bp.bestBits, 60000);
  };
  for (const [damping, seed] of BIG_PORTFOLIO) {
    if (spent >= 1250 || pool.left <= 0) break;
    const iters = Math.min(250, 1250 - spent, pool.left);
    const bp = new BP(puzzle, iters, damping, 1, seed);
    const solved = bp.search();
    spent += bp.iters; pool.left -= bp.iters;
    if (solved) return { text: bp.text(), solved: true };
    if (!best || bp.bestCost < best.cost) best = { bp, cost: bp.bestCost };
    const rep = tryRepair(bp);
    if (rep) return rep;
  }
  if (best && pool.left > 0 && spent < 1250) {
    const iters = Math.min(250, 1250 - spent, pool.left);
    const before = best.bp.iters;
    const solved = best.bp.resume(iters);
    pool.left -= best.bp.iters - before;
    if (solved) return { text: best.bp.text(), solved: true };
    if (best.bp.bestCost < best.cost) best.cost = best.bp.bestCost;
    const rep = tryRepair(best.bp);
    if (rep) return rep;
  }
  return { text: best.bp.text(), solved: false };
}
const pool = { left: 3200 };
for (let num = 1; num <= 10; num++) {
  const id = 'i' + String(num).padStart(3, '0');
  const puzzle = parsePuzzle(readFileSync(`/input/${id}/puzzle.txt`, 'utf8'));
  const area = puzzle.W * puzzle.H;
  const r = area <= 2500 ? solveExact(puzzle, 200000) : solveBig(puzzle, pool);
  mkdirSync(`/output/${id}`, { recursive: true });
  writeFileSync(`/output/${id}/solution.txt`, r.text);
}
