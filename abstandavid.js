/*! abstandavid.js – WebGL2 Chladni plate simulator & macro shader pipeline (zero deps). */
(function (root) {
  'use strict'
  var THEMES = {
    dark: {
      bg: '#171615',
      bgRGB: [23 / 255, 22 / 255, 21 / 255],
      inkHex: '#FDFDFD',
      ink: [253, 253, 253],
      inkRGB: [253 / 255, 253 / 255, 253 / 255],
      warmRGB: [255 / 255, 250 / 255, 240 / 255],
      coolRGB: [228 / 255, 234 / 255, 242 / 255],
      isDark: 1,
      u32: 0x00fdfdfd,
    },
    light: {
      bg: '#FDFDFD',
      bgRGB: [253 / 255, 253 / 255, 253 / 255],
      inkHex: '#171615',
      ink: [23, 22, 21],
      inkRGB: [23 / 255, 22 / 255, 21 / 255],
      warmRGB: [40 / 255, 34 / 255, 29 / 255],
      coolRGB: [18 / 255, 22 / 255, 28 / 255],
      isDark: 0,
      u32: 0x00151617,
    },
  }
  var NP = 22000, RD = 0.4, R_PLATE = 1.014, Z1 = 0.28, Z2 = 0.6, Z2I = 0.55, Z2O = 0.65, P = Math.PI
  var ANG = [0, 1, 2, 3, 4].map(function (k) { return -P / 2 + (k * 2 * P) / 5 })
  var WALL = 0.014, LO = [0, Z1 + WALL, Z2O], HI = [Z1 - WALL, Z2I, 1], LIQ = 0.16
  HI[0] = LO[1] - (Z2O - Z2I) // keep nucleus gap equal to inter-ring gap
  var LADDER = [[1, 3], [3, 5], [2, 6], [3, 7], [4, 8], [5, 9], [6, 10], [7, 11]]
  var SYMK = [0, 1, 2, 4, 3]
  var GRAIN_K = [0.7, 0.9, 1.1, 1.4]
  var GRAIN_SIZE_NORM = GRAIN_K.map(function (k) { return (k * 1.25) / (560 * RD) })
  var GRAIN_ALPHA_SCALE = 235 / 255
  var DUST_N = 30000, DUST_SIZE_NORM = 1 / (1000 * RD)
  var MIN_ZOOM = 0.35, MAX_ZOOM = 40

  var DEFAULT_MACRO = {
    irregularity: 0.72,
    softness: 0.68,
    motionBlur: 0.75,
    trails: 0.34,
    bloom: 0.42,
    dof: 0.35,
    texture: 0.35,
    fishbowl: 0,
    alive: 0.55,
  }

  var CFG = {
    NR: [0, 0.12, 0.05], NUCN: 0.05,
    QUOTA: 0.14,
    RK: 1.5, WSIG: 0.2,
    RSP: 2.2, HOME: 0.02, SETTLE: 25,
    IEDGE: 0.05, IGOC: 1.1,
    ICA: 0.9, ICB: 2.2, ICS0: 0.5, ICM: 0.27,
    NAMP: 0.006
  }
  var SLICES = [['euphoria', 'joy'], ['rage', 'anger'], ['despair', 'sadness'], ['revulsion', 'disgust'], ['panic', 'fear']]
  // muting.py sensor thresholds (sync if CFG changes there)
  var TUNE = { P_DEAD: 0.03, P_FULL: 0.2, V_DEAD: 0.2, V_FULL: 0.75 }

  var clamp01 = function (v) { v = +v; return v > 0 ? (v < 1 ? v : 1) : 0 }
  var nz = function (x, d, f) { return clamp01((x - d) / (f - d)) }
  var cl = function (v, a, b) { return v < a ? a : v > b ? b : v }
  var smoothstep = function (e0, e1, x) { var t = cl((x - e0) / (e1 - e0), 0, 1); return t * t * (3 - 2 * t) }
  var base = function (rho) {
    return rho < Z1 ? 0.3 * Math.min(1 - Math.exp(-Math.pow((rho - CFG.NR[1]) / 0.03, 2)), Math.min(1, rho / CFG.NR[2]))
      : rho < Z2 ? Math.sin((P * (rho - LO[1])) / (HI[1] - LO[1]))
      : Math.sin(P * Math.max(0, (rho - LO[2]) / (HI[2] - LO[2])))
  }
  var chl = function (n, m, x, y) { return Math.cos(n * P * x) * Math.cos(m * P * y) + Math.cos(m * P * x) * Math.cos(n * P * y) }
  var zw = function (rho, a, b) { return Math.min(1, Math.max(0, (rho - a) / 0.03)) * Math.min(1, Math.max(0, (b - rho) / 0.03)) }
  var angd = function (th, k) { var d = th - ANG[k]; return Math.atan2(Math.sin(d), Math.cos(d)) }

  var RDEN = function (u) { return 0.12 + Math.pow(Math.abs(2 * u - 1), 4) }
  var CDT = (function () { var n = 400, c = new Float32Array(n + 1), a = 0; c[0] = 0; for (var k = 1; k <= n; k++) { a += RDEN((k - 0.5) / n); c[k] = a } for (k = 0; k <= n; k++) c[k] /= a; return c })()
  var CDF = function (u) { var n = CDT.length - 1, f = Math.min(n, Math.max(0, u * n)), k = Math.min(n - 1, Math.floor(f)); return CDT[k] + (CDT[k + 1] - CDT[k]) * (f - k) }
  var CDI = function (v) { var lo = 0, hi = CDT.length - 1; while (hi - lo > 1) { var m = (lo + hi) >> 1; if (CDT[m] < v) lo = m; else hi = m } var d = CDT[hi] - CDT[lo] || 1; return (lo + (v - CDT[lo]) / d) / (CDT.length - 1) }

  var DUST_CACHE = null
  function getDustData() {
    if (DUST_CACHE) return DUST_CACHE
    var x = new Float32Array(DUST_N), y = new Float32Array(DUST_N), a = new Float32Array(DUST_N)
    var interleaved = new Float32Array(DUST_N * 8) // pos(2), attr(2), org(4)
    var sd = 7
    var rnd = function () {
      sd |= 0; sd = (sd + 0x6d2b79f5) | 0
      var q = Math.imul(sd ^ (sd >>> 15), 1 | sd)
      q = (q + Math.imul(q ^ (q >>> 7), 61 | q)) ^ q
      return ((q ^ (q >>> 14)) >>> 0) / 4294967296
    }
    for (var n = 0; n < DUST_N; n++) {
      var ang = 0, r = 0, inRing = false
      for (var tries = 0; tries < 8; tries++) {
        ang = rnd() * 6.2831853
        var zPick = rnd()
        if (zPick < 0.08) {
          r = Math.pow(rnd(), 0.72) * (HI[0] + 0.012)
          inRing = true
        } else if (zPick < 0.36) {
          var u1 = rnd()
          r = (LO[1] - 0.012) + u1 * ((HI[1] - LO[1]) + 0.024)
          inRing = true
        } else if (zPick < 0.92) {
          var u2 = rnd()
          r = (LO[2] - 0.014) + u2 * ((1 - LO[2]) + 0.016)
          inRing = true
        } else {
          r = Math.sqrt(rnd())
          inRing = false
        }
        r = cl(r, 0, 1.004)
        var cloud = 0.56 + 0.44 * (0.5 + 0.28 * Math.sin(3 * ang + 5.5 * r) + 0.22 * Math.cos(5 * ang - 6.5 * r + 1.3))
        if (rnd() < cloud) break
      }
      var dx = Math.cos(ang) * r, dy = Math.sin(ang) * r
      var sc = rnd(), oSize, da
      if (sc < 0.70) {
        oSize = 0.28 + rnd() * 0.42
        da = (inRing ? (7 + rnd() * 16) : (4 + rnd() * 10)) / 255
      } else if (sc < 0.95) {
        oSize = 0.68 + rnd() * 0.46
        da = (inRing ? (13 + rnd() * 21) : (7 + rnd() * 13)) / 255
      } else {
        oSize = inRing ? (1.12 + rnd() * 0.48) : (0.65 + rnd() * 0.35)
        da = (inRing ? (20 + rnd() * 24) : (9 + rnd() * 14)) / 255
      }
      var oRot = rnd() * 6.2831853
      var oTone = rnd()
      var oSeed = rnd()
      x[n] = dx; y[n] = dy; a[n] = da
      var o = n * 8
      interleaved[o] = dx; interleaved[o + 1] = dy
      interleaved[o + 2] = DUST_SIZE_NORM; interleaved[o + 3] = da
      interleaved[o + 4] = oSize; interleaved[o + 5] = oRot
      interleaved[o + 6] = oTone; interleaved[o + 7] = oSeed
    }
    DUST_CACHE = { x: x, y: y, a: a, interleaved: interleaved }
    return DUST_CACHE
  }

  function figF(k, v, x, y) {
    var p = Math.min(LADDER.length - 1.001, Math.max(0, v * (LADDER.length - 1)))
    var i = Math.floor(p), f = p - i, s = f * f * (3 - 2 * f)
    var u = x, w = y, sy = SYMK[k]
    if (sy & 1) u = -u
    if (sy & 2) w = -w
    if (sy & 4) { var t2 = u; u = w; w = t2 }
    u = u * 0.5 + 0.5; w = w * 0.5 + 0.5
    var a = LADDER[i], b = LADDER[i + 1]
    return (1 - s) * chl(a[0], a[1], u, w) + s * chl(b[0], b[1], u, w)
  }
  function oWin(th, fv) { var W = 0; for (var k = 0; k < 5; k++) W = Math.max(W, Math.min(1, fv[k] / 0.3) * Math.exp(-Math.pow(angd(th, k) / (0.22 * P), 4))); return W }
  function wS(th, fv) { var W = 0; for (var k = 0; k < 5; k++) W = Math.max(W, Math.min(1, fv[k] / 0.3) * Math.exp(-Math.pow(angd(th, k) / (CFG.WSIG * P), 2))); return W }
  function outerA(x, y, rho, th, fv) {
    var A = base(rho)
    if (rho >= Z2) { var ac = oWin(th, fv); A = (1 - ac) * A + ac * Math.sin((3 * P * (rho - Z2O)) / (1 - Z2O)) }
    var wo = zw(rho, Z2O - 0.02, 1.02)
    if (wo <= 0) return A
    var F = 0, G = 0, W = 0
    for (var k = 0; k < 5; k++) {
      var v = fv[k]
      if (v < 0.005) continue
      var d = angd(th, k)
      var g = v * Math.exp(-Math.pow(d / (0.2 * P), 2))
      F += g * figF(k, v, x, y); G += g
      W = Math.max(W, Math.min(1, v / 0.3) * Math.exp(-Math.pow(d / (0.17 * P), 4)))
    }
    if (G > 0.002) { var ws = W * wo; A = A * (1 - ws) + (ws * (F / G + LIQ)) / (1 + LIQ) }
    return A
  }

  function Engine(tone) {
    this.px = new Float32Array(NP); this.py = new Float32Array(NP); this.pz = new Uint8Array(NP)
    this.vx = new Float32Array(NP); this.vy = new Float32Array(NP); this.GO = new Float32Array(NP)
    this.svx = new Float32Array(NP); this.svy = new Float32Array(NP)
    this.RL = new Float32Array(NP); this.HX = new Float32Array(NP); this.HY = new Float32Array(NP)
    this.EG = new Uint8Array(NP); this.EW = new Float32Array(NP)
    this.gs = new Uint8Array(NP); this.ga = new Float32Array(NP)
    this.gPos = new Float32Array(NP * 2)
    this.gVel = new Float32Array(NP * 2)
    this.gAttr = new Float32Array(NP * 2)
    this.gOrg = new Float32Array(NP * 4)  // [sizeMult, rotAngle, toneWarmth, shapeSeed]
    this.gMeta = new Float32Array(NP * 2) // [role (0=nuc,1=in,2=out,3=inEdge,4=outEdge), phase]
    this.idleMix = 0
    this.idleVelScale = 1
    this.theme = THEMES[tone] || THEMES.dark
    this.shape = 'square'
    this.dust = true
    this.macroMode = 'auto'
    this.macro = {
      irregularity: DEFAULT_MACRO.irregularity,
      softness: DEFAULT_MACRO.softness,
      motionBlur: DEFAULT_MACRO.motionBlur,
      trails: DEFAULT_MACRO.trails,
      bloom: DEFAULT_MACRO.bloom,
      dof: DEFAULT_MACRO.dof,
      texture: DEFAULT_MACRO.texture,
      fishbowl: DEFAULT_MACRO.fishbowl,
      alive: DEFAULT_MACRO.alive,
    }
    this.target = { skin: 0, f: [0, 0, 0, 0, 0] }
    this.sm = { skin: 0, f: [0, 0, 0, 0, 0] }
    this.smooth = 0.8
    this.clock = 0; this.lastChange = [0, 0, 0]; this.prevS = 0; this.prevF = [0, 0, 0, 0, 0]
    this.posDirty = true
    for (var i = 0; i < NP; i++) {
      this.GO[i] = (Math.random() + Math.random() + Math.random() - 1.5) * 0.24
      this.RL[i] = Math.random()
      var q = Math.random()
      var sc = q < 0.55 ? 0 : q < 0.85 ? 1 : q < 0.97 ? 2 : 3
      var al = 0.32 + Math.random() * 0.5
      this.gs[i] = sc
      this.ga[i] = al
      this.gAttr[i * 2] = GRAIN_SIZE_NORM[sc]
      this.gAttr[i * 2 + 1] = al * GRAIN_ALPHA_SCALE
      var u = Math.random()
      var sizeMult = 0.52 + Math.pow(u, 1.45) * 1.28
      var oi = i * 4
      this.gOrg[oi] = sizeMult
      this.gOrg[oi + 1] = Math.random() * 6.28318
      this.gOrg[oi + 2] = Math.random()
      this.gOrg[oi + 3] = Math.random()
    }
    this.scatter()
    this.placeRest()
  }
  Engine.prototype.scatter = function () {
    var px = this.px, py = this.py, pz = this.pz, NR = CFG.NR
    var m1 = (LO[1] + HI[1]) / 2, m2 = (LO[2] + HI[2]) / 2, A1 = HI[1] * HI[1] - LO[1] * LO[1], A2 = 1 - LO[2] * LO[2]
    var Wd = [[(A1 * LO[1]) / (LO[1] + HI[1]), LO[1], m1], [(A1 * HI[1]) / (LO[1] + HI[1]), m1, HI[1]], [(A2 * LO[2]) / (LO[2] + 1), LO[2], m2], [A2 / (LO[2] + 1), m2, 1]]
    var tot = 0, i, j, w, u
    for (j = 0; j < 4; j++) tot += Wd[j][0]
    for (i = 0; i < NP; i++) {
      var a = Math.random() * 6.2832, r = Math.sqrt(Math.random())
      if (r < HI[0] || Math.random() < CFG.NUCN) {
        var q = Math.random()
        r = q < 0.38 ? Math.sqrt(Math.random()) * NR[2] : q < 0.75 ? Math.max(0, NR[1] + (Math.random() + Math.random() + Math.random() - 1.5) * 0.03) : Math.sqrt(Math.random()) * HI[0]
        r = Math.min(r, HI[0])
      } else {
        u = Math.random() * tot; w = Wd[0]
        for (j = 0; j < 4; j++) { if (u < Wd[j][0]) { w = Wd[j]; break } u -= Wd[j][0] }
        r = w[1] + Math.random() * (w[2] - w[1])
      }
      px[i] = Math.cos(a) * r; py[i] = Math.sin(a) * r; pz[i] = r < Z1 ? 0 : r < Z2 ? 1 : 2
    }
    this.EG.fill(0)
    var Wq = [[LO[1], 1], [HI[1], 1], [LO[2], 2], [1, 2]], tq = LO[1] + HI[1] + LO[2] + 1, M = Math.round(NP * CFG.QUOTA)
    for (i = 0; i < M; i++) {
      u = Math.random() * tq; w = Wq[0]
      for (j = 0; j < 4; j++) { if (u < Wq[j][0]) { w = Wq[j]; break } u -= Wq[j][0] }
      var b = Math.random() * 6.2832
      px[i] = Math.cos(b) * w[0]; py[i] = Math.sin(b) * w[0]; pz[i] = w[1]; this.EG[i] = 1; this.EW[i] = w[0]
    }
    for (i = 0; i < NP; i++) {
      var role = pz[i] === 0 ? 0 : (this.EG[i] ? (pz[i] === 1 ? 3 : 4) : pz[i])
      this.gMeta[i * 2] = role
      this.gMeta[i * 2 + 1] = i * 0.618
    }
  }
  Engine.prototype.syncPackedPos = function (zeroVel) {
    var px = this.px, py = this.py, pz = this.pz, vx = this.vx, vy = this.vy, gp = this.gPos
    var NA = CFG.NAMP, tb = this.clock, hi0 = HI[0]
    for (var i = 0; i < NP; i++) {
      var x = vx[i], y = vy[i]
      if (NA && pz[i] === 0) {
        var bx = px[i], by = py[i], qn = Math.min(1, Math.hypot(bx, by) / hi0), ph = i * 0.618
        x = bx + NA * Math.sin(tb * 1.9 + ph * 7) * qn
        y = by + NA * Math.cos(tb * 1.6 + ph * 11) * qn
        vx[i] = x; vy[i] = y
      }
      gp[i * 2] = x; gp[i * 2 + 1] = y
    }
    if (zeroVel) {
      this.svx.fill(0); this.svy.fill(0); this.gVel.fill(0)
    }
    this.posDirty = true
  }
  Engine.prototype.placeRest = function () {
    for (var i = 0; i < NP; i++) {
      var z = this.pz[i]
      if (z === 0 || this.EG[i]) continue
      var a = Math.atan2(this.py[i], this.px[i]), r = LO[z] + (HI[z] - LO[z]) * CDI(this.RL[i])
      this.px[i] = this.HX[i] = Math.cos(a) * r; this.py[i] = this.HY[i] = Math.sin(a) * r
    }
    this.vx.set(this.px); this.vy.set(this.py)
    this.syncPackedPos(true)
  }
  Engine.prototype.FR = function (i, x, y, skin, fv) {
    var r = Math.hypot(x, y), th = Math.atan2(y, x), z = this.pz[i]
    var u = cl((r - LO[z]) / (HI[z] - LO[z]), 0, 1), rest = (CDF(u) - this.RL[i]) * CFG.RK, w, fig
    if (z === 2) {
      w = wS(th, fv); fig = w < 0.01 ? 0 : outerA(x, y, r, th, fv) - this.GO[i]
    } else {
      var sk = Math.min(1, skin * 1.15), uu = (r - Z1) / (Z2I - Z1)
      var s2 = sk < 0.39 ? (sk * CFG.ICS0) / 0.39 : CFG.ICS0 + (sk - 0.39) * CFG.ICM
      var f = Math.sin(2 * P * uu) * Math.cos(4 * th + CFG.ICA) + 0.7 * Math.sin(3 * P * uu) * Math.cos(6 * th + CFG.ICB)
      fig = (1 - s2) * Math.sin(3 * P * uu) + s2 * 1.2 * f - this.GO[i] * CFG.IGOC
      var e = Math.min(u, 1 - u)
      w = cl((sk - 0.12) / 0.25, 0, 1) * (1 - Math.exp(-Math.pow(e / CFG.IEDGE, 2)))
    }
    return (1 - w) * rest + w * fig
  }
  Engine.prototype.stepSand = function (skin, fv, force) {
    var px = this.px, py = this.py, pz = this.pz, EG = this.EG, EW = this.EW, HX = this.HX, HY = this.HY
    var now = this.clock, LC = this.lastChange, sk = Math.min(1, skin * 1.15)
    for (var i = 0; i < NP; i++) {
      var z = pz[i]
      if (z === 0) continue
      var x = px[i], y = py[i], th, act, r0
      if (EG[i]) {
        th = Math.atan2(y, x)
        act = z === 2 ? oWin(th, fv) : sk
        act = Math.max(0.03, (act - 0.15) / 0.85)
        th += (Math.random() - 0.5) * 0.03 * act
        r0 = EW[i] + (EW[i] === LO[z] ? 1 : -1) * Math.abs(Math.random() - 0.5) * 0.006 * act
        px[i] = Math.cos(th) * r0; py[i] = Math.sin(th) * r0
        continue
      }
      var rho = Math.hypot(x, y)
      var A = this.FR(i, x, y, skin, fv), st = 0.0002
      if (z === 1) st += zw(rho, Z1, Z2I + 0.02) * 0.0003
      st = (st + Math.abs(A) * 0.03) * CFG.RSP
      var ox = x, oy = y
      x += (Math.random() - 0.5) * st; y += (Math.random() - 0.5) * st
      var a1 = Math.abs(this.FR(i, x, y, skin, fv)), a0 = Math.abs(A)
      if (a1 > a0 && Math.random() > Math.exp(-(a1 - a0) / 0.05)) { x = ox; y = oy }
      var wz = z === 2 ? wS(Math.atan2(y, x), fv) : Math.max(0, (sk - 0.15) / 0.85)
      if (wz < 0.5) { var kh = CFG.HOME * (1 - 2 * wz); x += (HX[i] - x) * kh; y += (HY[i] - y) * kh }
      var r2 = Math.hypot(x, y) + 1e-9, lim = Math.min(HI[z], Math.max(LO[z], r2))
      if (lim !== r2) { x *= lim / r2; y *= lim / r2 }
      px[i] = x; py[i] = y
    }
    var vx = this.vx, vy = this.vy, svx = this.svx, svy = this.svy, gp = this.gPos, gv = this.gVel
    var NA = CFG.NAMP, tb = this.clock, hi0 = HI[0]
    for (var n = 0; n < NP; n++) {
      var prevX = vx[n], prevY = vy[n], nx, ny
      if (NA && pz[n] === 0) {
        var bx = px[n], by = py[n], qn = Math.min(1, Math.hypot(bx, by) / hi0), ph = n * 0.618
        nx = bx + NA * Math.sin(tb * 1.9 + ph * 7) * qn
        ny = by + NA * Math.cos(tb * 1.6 + ph * 11) * qn
      } else {
        nx = prevX + 0.3 * (px[n] - prevX)
        ny = prevY + 0.3 * (py[n] - prevY)
      }
      var dx = nx - prevX, dy = ny - prevY
      var nvx = svx[n] * 0.28 + dx * 0.72, nvy = svy[n] * 0.28 + dy * 0.72
      vx[n] = nx; vy[n] = ny
      svx[n] = nvx; svy[n] = nvy
      var o = n * 2
      gp[o] = nx; gp[o + 1] = ny
      gv[o] = nvx; gv[o + 1] = nvy
    }
    this.posDirty = true
  }
  Engine.prototype.seed = function () {
    this.placeRest()
    var skin = this.sm.skin, f = this.sm.f, px = this.px, py = this.py, pz = this.pz
    for (var i = 0; i < NP; i++) {
      var z = pz[i]
      if (z === 0 || this.EG[i]) continue
      var a0 = Math.atan2(py[i], px[i]), bx = px[i], by = py[i], best = Math.abs(this.FR(i, bx, by, skin, f))
      for (var k = 0; k < 24 && best > 0.02; k++) {
        var a = a0 + (Math.random() - 0.5) * 0.4, r = LO[z] + Math.random() * (HI[z] - LO[z])
        var x = Math.cos(a) * r, y = Math.sin(a) * r, A = Math.abs(this.FR(i, x, y, skin, f))
        if (A < best) { best = A; bx = x; by = y }
      }
      px[i] = bx; py[i] = by
    }
    for (var j = 0; j < 12; j++) this.stepSand(skin, f, true)
    this.vx.set(px); this.vy.set(py)
    this.syncPackedPos(true)
    this.lastChange = [this.clock, this.clock, this.clock]
  }
  Engine.prototype.step = function (dt) {
    var a = 1 - Math.exp(-dt / Math.max(0.001, this.smooth)), t = this.target, sm = this.sm, k
    sm.skin += a * (t.skin - sm.skin)
    for (k = 0; k < 5; k++) sm.f[k] += a * (t.f[k] - sm.f[k])
    this.clock += dt
    if (Math.abs(sm.skin - this.prevS) > 4e-4) this.lastChange[1] = this.clock
    for (k = 0; k < 5; k++) if (Math.abs(sm.f[k] - this.prevF[k]) > 4e-4) { this.lastChange[2] = this.clock; break }
    this.prevS = sm.skin; this.prevF = sm.f.slice()
    this.stepSand(sm.skin, sm.f, false)
  }
  Engine.prototype.computeMacroMix = function (zoom) {
    if (this.macroMode === 'off') return 0
    if (this.macroMode === 'on') return 1
    return smoothstep(1.15, 3.8, zoom)
  }

  Engine.prototype.toSVG = function (options) {
    options = options || {}
    var S = options.size > 0 ? +options.size : 1000
    var includeDust = options.dust != null ? !!options.dust : this.dust
    var shape = options.shape || this.shape || 'square'
    var transparentInside = !!options.transparentInside
    var prec = options.precision != null ? cl(Math.round(options.precision), 1, 4) : 2
    var view = options.cropToView && options.view ? options.view : { zoom: 1, panX: 0, panY: 0 }
    var c = S / 2, Rp = RD * S, plateR = Rp * R_PLATE
    var fmt = function (v) { return (+v.toFixed(prec)).toString() }
    var vw = S / view.zoom
    var vbx = c + view.panX * Rp - vw / 2
    var vby = c + view.panY * Rp - vw / 2
    var theme = this.theme
    var clipId = options.clipId || 'abstand-plate-clip'
    var descParts = ['skin=' + this.sm.skin.toFixed(2)]
    for (var dk = 0; dk < 5; dk++) descParts.push(SLICES[dk][0] + '=' + this.sm.f[dk].toFixed(2))

    var out = []
    if (!options.inline) out.push('<?xml version="1.0" encoding="UTF-8"?>')
    out.push(
      '<svg xmlns="http://www.w3.org/2000/svg" viewBox="' +
        fmt(vbx) + ' ' + fmt(vby) + ' ' + fmt(vw) + ' ' + fmt(vw) +
        '" width="' + fmt(S) + '" height="' + fmt(S) + '" shape-rendering="geometricPrecision">'
    )
    out.push('<title>Abstand</title>')
    out.push('<desc>' + descParts.join(' ') + '</desc>')
    out.push('<defs><clipPath id="' + clipId + '"><circle cx="' + fmt(c) + '" cy="' + fmt(c) + '" r="' + fmt(plateR) + '"/></clipPath></defs>')
    out.push('<g id="abstand-sand">')
    if (!transparentInside) {
      out.push('<circle id="plate" cx="' + fmt(c) + '" cy="' + fmt(c) + '" r="' + fmt(plateR) + '" fill="' + theme.bg + '"/>')
    }

    if (includeDust) {
      var dust = getDustData(), ds = DUST_SIZE_NORM * Rp, dhs = ds / 2
      var dsStr = fmt(ds), dNegStr = fmt(-ds), drStr = fmt(dhs), ddStr = fmt(ds)
      var dBuckets = [[], [], [], []], dAlphas = ['0.07', '0.1', '0.13', '0.16']
      var aMinD = 14 / 255, aSpanD = 30 / 255
      for (var n = 0; n < DUST_N; n++) {
        var b = Math.min(3, Math.floor(((dust.a[n] - aMinD) / aSpanD) * 4))
        var cx = c + dust.x[n] * Rp, cy = c + dust.y[n] * Rp
        if (shape === 'circle') {
          dBuckets[b].push('M' + fmt(cx - dhs) + ' ' + fmt(cy) + 'a' + drStr + ' ' + drStr + ' 0 1 0 ' + ddStr + ' 0a' + drStr + ' ' + drStr + ' 0 1 0 ' + dNegStr + ' 0')
        } else {
          dBuckets[b].push('M' + fmt(cx - dhs) + ' ' + fmt(cy - dhs) + 'h' + dsStr + 'v' + dsStr + 'h' + dNegStr + 'z')
        }
      }
      out.push('<g id="dust" fill="' + theme.inkHex + '" clip-path="url(#' + clipId + ')">')
      for (var db = 0; db < 4; db++) {
        if (dBuckets[db].length) out.push('<path fill-opacity="' + dAlphas[db] + '" d="' + dBuckets[db].join('') + '"/>')
      }
      out.push('</g>')
    }

    var NB = 8, aMin = 0.32 * GRAIN_ALPHA_SCALE, aMax = 0.82 * GRAIN_ALPHA_SCALE, aStep = (aMax - aMin) / NB
    var groupNames = ['nucleus', 'ring-inner', 'ring-outer', 'borders']
    var groups = []
    for (var g = 0; g < 4; g++) {
      var arr = []
      for (var bb = 0; bb < NB; bb++) arr.push([])
      groups.push(arr)
    }
    var sizeStr = GRAIN_SIZE_NORM.map(function (sn) { return fmt(sn * Rp) })
    var halfPx = GRAIN_SIZE_NORM.map(function (sn) { return (sn * Rp) / 2 })
    var radStr = halfPx.map(function (hp) { return fmt(hp) })
    var vx = this.vx, vy = this.vy, pz = this.pz, EG = this.EG, gs = this.gs, ga = this.ga
    for (var i = 0; i < NP; i++) {
      var grpIdx = EG[i] ? 3 : pz[i]
      var effA = ga[i] * GRAIN_ALPHA_SCALE
      var bi = Math.min(NB - 1, Math.max(0, Math.floor((effA - aMin) / aStep)))
      var sc = gs[i]
      var gx = c + vx[i] * Rp, gy = c + vy[i] * Rp
      if (shape === 'circle') {
        groups[grpIdx][bi].push('<circle cx="' + fmt(gx) + '" cy="' + fmt(gy) + '" r="' + radStr[sc] + '"/>')
      } else {
        var hs = halfPx[sc], ss = sizeStr[sc]
        groups[grpIdx][bi].push('<rect x="' + fmt(gx - hs) + '" y="' + fmt(gy - hs) + '" width="' + ss + '" height="' + ss + '"/>')
      }
    }
    out.push('<g id="sand" fill="' + theme.inkHex + '" clip-path="url(#' + clipId + ')">')
    for (var gi = 0; gi < 4; gi++) {
      out.push('<g id="' + groupNames[gi] + '">')
      for (var b2 = 0; b2 < NB; b2++) {
        if (!groups[gi][b2].length) continue
        var op = (aMin + (b2 + 0.5) * aStep).toFixed(2)
        out.push('<g fill-opacity="' + op + '">' + groups[gi][b2].join('') + '</g>')
      }
      out.push('</g>')
    }
    out.push('</g>')
    out.push('</g></svg>')
    return out.join('\n')
  }

  var ACCUM_VS = [
    '#version 300 es',
    'precision highp float;',
    'precision highp int;',
    'in vec2 aCorner;',
    'in vec2 aPos;',
    'in vec2 aAttr;',       // x = baseSizeNorm, y = baseAlpha
    'in vec4 aOrg;',        // x = continuousSizeMult, y = rotAngle, z = toneWarmth, w = shapeSeed
    'in vec2 aVel;',        // smoothed displacement in plate units per frame
    'in vec2 aMeta;',       // x = role (0=nuc, 1=in, 2=out, 3=inEdge, 4=outEdge), y = phase
    'uniform vec2 uPan;',
    'uniform float uZoom;',
    'uniform vec2 uRes;',
    'uniform float uRD;',
    'uniform float uMacro;',
    'uniform float uIrreg;',
    'uniform float uSoft;',
    'uniform float uMotionBlur;',
    'uniform float uDof;',
    'uniform float uFish;',
    'uniform float uTime;',
    'uniform int uIsSand;',        // 0=dust, 1=sand
    'uniform float uDustAct[6];',  // [skin, f0..f4]
    'uniform float uIdleMix;',
    'uniform float uAlive;',
    'uniform float uIdleVel;',     // 0 during freeze/static export
    'out vec2 vLocalPx;',
    'out float vPxSize;',
    'out float vAlpha;',
    'out vec4 vOrg;',
    'out vec2 vVelDir;',
    'out float vVelLen;',
    'out float vSoftPx;',
    'out float vDofFactor;',
    'void main() {',
    '  float minDim = min(uRes.x, uRes.y);',
    '  float pxPerUnit = uRD * minDim * uZoom;',
    '  vec2 pos = aPos;',
    '  vec2 partVel = aVel;',
    '  if (uIsSand == 0) {',
    '    float rp = length(pos);',
    '    float th = atan(pos.y, pos.x);',
    '    float act = 0.0;',
    '    float freq = 1.85;',
    '    if (rp < 0.28) {',
    '      act = 0.44 * clamp(rp / 0.194, 0.0, 1.0);',
    '      freq = 1.85;',
    '    } else if (rp < 0.60) {',
    '      float inMask = smoothstep(0.24, 0.30, rp) * (1.0 - smoothstep(0.54, 0.60, rp));',
    '      act = (0.42 + 0.36 * smoothstep(0.08, 0.72, uDustAct[0])) * inMask;',
    '      freq = 1.95;',
    '    } else {',
    '      float wMax = 0.0;',
    '      for (int k = 0; k < 5; k++) {',
    '        float angK = -1.5707963 + float(k) * 1.2566371;',
    '        float d = atan(sin(th - angK), cos(th - angK));',
    '        float dn = d / 0.65;',
    '        wMax = max(wMax, smoothstep(0.08, 0.72, uDustAct[k + 1]) * exp(-(dn * dn)));',
    '      }',
    '      act = (0.42 + 0.36 * wMax) * smoothstep(0.60, 0.66, rp);',
    '      freq = 2.0;',
    '    }',
    '    if (act > 0.005 && uAlive > 0.001) {',
    '      float ph1 = aOrg.y * 1.7 + aOrg.w * 29.3;',
    '      float ph2 = aOrg.y * 2.3 + aOrg.w * 43.7;',
    '      float amp = 0.0022 * act * (0.65 + 0.55 * aOrg.z) * (uAlive * 1.82);',
    '      pos += amp * vec2(sin(uTime * freq + ph1), cos(uTime * (freq * 0.87) + ph2));',
    '    }',
    '  } else if (uIdleMix > 0.001 && uAlive > 0.001) {',
    '    float role = aMeta.x;',
    '    float ph = aMeta.y;',
    '    float rp = length(pos);',
    '    float f1 = 1.58 + 0.52 * fract(aOrg.w * 3.71);',
    '    float f2 = 2.39 + 0.64 * fract(aOrg.w * 11.13);',
    '    float f3 = 3.71 + 0.76 * fract(aOrg.w * 23.47);',
    '    float p1 = ph * 7.0 + aOrg.y;',
    '    float p2 = ph * 11.0 + aOrg.w * 41.3;',
    '    float p3 = ph * 17.0 + aOrg.z * 29.7;',
    '    float s1 = sin(uTime * f1 + p1), c1 = cos(uTime * f1 + p1);',
    '    float s2 = sin(uTime * f2 + p2), c2 = cos(uTime * f2 + p2);',
    '    float s3 = sin(uTime * f3 + p3), c3 = cos(uTime * f3 + p3);',
    '    /* RMS normalized (~0.69) to match nucleus amplitude */',
    '    vec2 osc = vec2(0.85 * s1 + 0.42 * c2 + 0.22 * s3, 0.85 * c1 + 0.42 * s2 - 0.22 * c3);',
    '    vec2 dOsc = vec2(0.85 * f1 * c1 - 0.42 * f2 * s2 + 0.22 * f3 * c3, -0.85 * f1 * s1 + 0.42 * f2 * c2 + 0.22 * f3 * s3) * (1.0 / 60.0);',
    '    float aliveScale = uIdleMix * (uAlive * 1.82);',
    '    vec2 delta = vec2(0.0);',
    '    vec2 dDelta = vec2(0.0);',
    '    if (role < 0.5) {',
    '      float qn = clamp(rp / 0.194, 0.0, 1.0);',
    '      float nAmp = 0.0056 * qn * aliveScale;',
    '      float ns = sin(uTime * 1.9 + ph * 7.0), nc = cos(uTime * 1.9 + ph * 7.0);',
    '      float ms = sin(uTime * 1.6 + ph * 11.0), mc = cos(uTime * 1.6 + ph * 11.0);',
    '      delta = nAmp * (0.65 * vec2(ns, mc) + 0.35 * osc);',
    '      dDelta = nAmp * (0.65 * vec2(1.9 * nc, -1.6 * ms) * (1.0 / 60.0) + 0.35 * dOsc);',
    '    } else {',
    '      float energy = uDustAct[0];',
    '      if (role > 1.5 && (role < 2.5 || role > 3.5)) {',
    '        float th = atan(pos.y, pos.x);',
    '        float wMax = 0.0;',
    '        for (int k = 0; k < 5; k++) {',
    '          float angK = -1.5707963 + float(k) * 1.2566371;',
    '          float d = atan(sin(th - angK), cos(th - angK));',
    '          float dn = d / 0.65;',
    '          wMax = max(wMax, uDustAct[k + 1] * exp(-(dn * dn)));',
    '        }',
    '        energy = wMax;',
    '      }',
    '      float act = 0.92 + 0.20 * smoothstep(0.05, 0.85, energy);',
    '      if (role > 2.5) {',
    '        vec2 radB = rp > 0.001 ? (pos / rp) : vec2(1.0, 0.0);',
    '        vec2 tanB = vec2(-radB.y, radB.x);',
    '        float varB = 0.78 + 0.44 * aOrg.z;',
    '        float tAmp = 0.0056 * act * varB * aliveScale;',
    '        float rAmp = 0.0019 * act * varB * aliveScale;',
    '        delta = tanB * (tAmp * osc.x) + radB * (rAmp * osc.y);',
    '        dDelta = tanB * (tAmp * dOsc.x) + radB * (rAmp * dOsc.y);',
    '      } else {',
    '        float bAmp = 0.0054 * act * (0.76 + 0.48 * aOrg.z) * aliveScale;',
    '        delta = bAmp * osc;',
    '        dDelta = bAmp * dOsc;',
    '      }',
    '    }',
    '    pos += delta;',
    '    partVel += dDelta * uIdleVel;',
    '  }',
    '  vec2 centerNdc = vec2(',
    '    (pos.x - uPan.x) * pxPerUnit * (2.0 / uRes.x),',
    '    -(pos.y - uPan.y) * pxPerUnit * (2.0 / uRes.y)',
    '  );',
    '  vec2 aspect = uRes / minDim;',
    '  float cornerR = length(aspect);',
    '  vec2 lc = (centerNdc * aspect) / cornerR;',
    '  float rLin = length(lc);',
    '  float kFish = uFish * 2.35;',
    '  float rOut = rLin, sRad = 1.0, sTan = 1.0;',
    '  vec2 radNdc = vec2(1.0, 0.0);',
    '  if (kFish > 0.001) {',
    '    float ak = atan(kFish);',
    '    float cScale = kFish / ak;',
    '    if (rLin > 0.0001) {',
    '      radNdc = lc / rLin;',
    '      rOut = atan(rLin * kFish) / ak;',
    '      sTan = rOut / rLin;',
    '      sRad = cScale / (1.0 + (rLin * kFish) * (rLin * kFish));',
    '    } else {',
    '      sTan = cScale;',
    '      sRad = cScale;',
    '    }',
    '  }',
    '  vec2 fishNdc = kFish > 0.001 ? (((rLin > 0.0001 ? radNdc * rOut : vec2(0.0)) * cornerR) / aspect) : centerNdc;',
    '  vec2 radPx = vec2(radNdc.x, -radNdc.y);',
    '  vec2 tanPx = vec2(-radPx.y, radPx.x);',
    '  float lensScale = sqrt(max(0.05, sRad * sTan));',
    '  float sizeMult = mix(1.0, aOrg.x * 1.12, uMacro * (0.35 + 0.65 * uIrreg));',
    '  float pxSize = aAttr.x * sizeMult * pxPerUnit * lensScale;',
    '  float focusDist = length(fishNdc * vec2(0.72, 1.08));',
    '  float dofBand = smoothstep(0.24, 1.15, focusDist);',
    '  float dofPx = (uMacro * uDof + uFish * 0.22 * smoothstep(0.35, 1.05, rOut)) * dofBand * (1.8 + 0.32 * pxSize);',
    '  float softPx = mix(0.5, 0.5 + uSoft * (0.42 + 0.24 * pxSize), uMacro) + dofPx;',
    '  vec2 rawVelPx = partVel * pxPerUnit * (uMacro * uMotionBlur * 4.2);',
    '  vec2 velPx = kFish > 0.001 ? (radPx * (dot(rawVelPx, radPx) * sRad) + tanPx * (dot(rawVelPx, tanPx) * sTan)) : rawVelPx;',
    '  float rawLen = length(velPx);',
    '  float maxStreak = max(pxSize * 6.5, 30.0);',
    '  float velLen = min(rawLen, maxStreak);',
    '  vec2 velDir = rawLen > 0.05 ? (velPx / rawLen) : vec2(1.0, 0.0);',
    '  vec2 velPerp = vec2(-velDir.y, velDir.x);',
    '  float shapePad = mix(1.0, 1.85, uMacro);',
    '  float hx = 0.5 * (pxSize * shapePad + velLen) + softPx * 1.4 + 1.5;',
    '  float hy = 0.5 * (pxSize * shapePad) + softPx * 1.4 + 1.5;',
    '  vec2 offsetPx = velDir * (aCorner.x * hx) + velPerp * (aCorner.y * hy);',
    '  vec2 screenOffPx = offsetPx;',
    '  if (kFish > 0.001) {',
    '    float sq = sqrt(clamp(sRad / max(0.001, sTan), 0.32, 1.0));',
    '    screenOffPx = radPx * (dot(offsetPx, radPx) * sq) + tanPx * (dot(offsetPx, tanPx) / sq);',
    '  }',
    '  vec2 offsetNdc = vec2(screenOffPx.x * (2.0 / uRes.x), -screenOffPx.y * (2.0 / uRes.y));',
    '  gl_Position = vec4(fishNdc + offsetNdc, 0.0, 1.0);',
    '  float streakAtten = (pxSize + 0.8) / (pxSize + 0.8 + velLen * 0.72);',
    '  float dofRatio = (pxSize + 1.0) / (pxSize + 1.0 + dofPx * 1.15);',
    '  float energy = clamp(streakAtten * mix(1.0, dofRatio * dofRatio, 0.65), 0.14, 1.0);',
    '  vLocalPx = offsetPx;',
    '  vPxSize = pxSize;',
    '  vAlpha = aAttr.y * energy;',
    '  vOrg = vec4(aOrg.x, aOrg.y + velLen * 0.12 * (aOrg.w - 0.5) + uTime * 0.0, aOrg.z, aOrg.w);',
    '  vVelDir = velDir;',
    '  vVelLen = velLen;',
    '  vSoftPx = softPx;',
    '  vDofFactor = dofBand * uDof * uMacro;',
    '}'
  ].join('\n')

  var ACCUM_FS = [
    '#version 300 es',
    'precision highp float;',
    'precision highp int;',
    'in vec2 vLocalPx;',
    'in float vPxSize;',
    'in float vAlpha;',
    'in vec4 vOrg;',
    'in vec2 vVelDir;',
    'in float vVelLen;',
    'in float vSoftPx;',
    'in float vDofFactor;',
    'uniform int uShape;',      // 0=square, 1=circle
    'uniform int uIsSand;',     // R=dust, G=sand, B=tone, A=glow
    'uniform float uMacro;',
    'uniform float uIrreg;',
    'uniform float uSoft;',
    'uniform float uTexture;',
    'out vec4 fragColor;',
    'float hash21(vec2 p) {',
    '  p = fract(p * vec2(123.34, 456.21));',
    '  p += dot(p, p + 45.32);',
    '  return fract(p.x * p.y);',
    '}',
    'void main() {',
    '  float halfPx = 0.5 * vPxSize;',
    '  float covOrig = 0.0;',
    '  if (uMacro < 0.999) {',
    '    if (uShape == 0) {',
    '      vec2 c = clamp(min(halfPx + 0.5 - abs(vLocalPx), vec2(vPxSize)), 0.0, 1.0);',
    '      covOrig = c.x * c.y;',
    '    } else {',
    '      covOrig = clamp(halfPx + 0.5 - length(vLocalPx), 0.0, 1.0) * min(1.0, vPxSize);',
    '    }',
    '  }',
    '  float covOrg = 0.0;',
    '  float glowBoost = 0.0;',
    '  if (uMacro > 0.001) {',
    '    float halfSeg = 0.5 * vVelLen;',
    '    float along = vVelLen > 0.05 ? clamp(dot(vLocalPx, vVelDir), -halfSeg, halfSeg) : 0.0;',
    '    vec2 p = vLocalPx - vVelDir * along;',
    '    float ca = cos(vOrg.y), sa = sin(vOrg.y);',
    '    vec2 q = vec2(ca * p.x + sa * p.y, -sa * p.x + ca * p.y);',
    '    float aspect = mix(1.0, 0.82 + fract(vOrg.w * 7.91) * 0.36, uIrreg);',
    '    q.x /= aspect;',
    '    q.y *= aspect;',
    '    float ang = atan(q.y, q.x);',
    '    float ph1 = fract(vOrg.w * 13.37) * 6.28318;',
    '    float ph2 = fract(vOrg.w * 47.13) * 6.28318;',
    '    float ph3 = fract(vOrg.w * 91.71) * 6.28318;',
    '    float wobble = 0.13 * cos(2.0 * ang + ph1) + 0.09 * cos(3.0 * ang + ph2) + 0.04 * cos(5.0 * ang + ph3);',
    '    float orgR = max(0.35, halfPx * (1.0 + wobble * uIrreg));',
    '    float streakMix = smoothstep(0.6, max(2.5, vPxSize * 0.75), vVelLen);',
    '    float trailPos = clamp(dot(vLocalPx, vVelDir) / max(1.0, halfSeg + orgR), -1.0, 1.0);',
    '    float trailFade = mix(1.0, mix(0.62, 1.06, 0.5 + 0.5 * trailPos), streakMix);',
    '    float r = length(q);',
    '    float dist;',
    '    if (uShape == 0) {',
    '      float sqHalf = max(0.35, halfPx * (0.94 + wobble * uIrreg * 0.72));',
    '      float cr = sqHalf * (0.14 + 0.22 * uSoft);',
    '      vec2 b = max(vec2(0.1), vec2(sqHalf - cr));',
    '      vec2 dBox = abs(q) - b;',
    '      dist = length(max(dBox, 0.0)) + min(max(dBox.x, dBox.y), 0.0) - cr;',
    '    } else {',
    '      dist = r - orgR;',
    '    }',
    '    float feath = max(0.55, vSoftPx);',
    '    if (uIsSand == 0) feath = feath * 1.38 + 0.35;',
    '    float edge = 1.0 - smoothstep(-feath * 0.55, feath, dist);',
    '    vec2 coreOff = vec2(0.14, 0.14) * orgR;',
    '    float rCore = length(q + coreOff) / max(0.5, orgR * 1.15);',
    '    float radialTone = mix(1.0, 0.72 + 0.34 * exp(-rCore * rCore * 1.35), 0.45 + 0.55 * uSoft);',
    '    float micro = 1.0 + uTexture * smoothstep(3.5, 14.0, vPxSize) * (hash21(floor(q * 0.65) + vOrg.w * 73.0) - 0.5) * 0.16;',
    '    float subScale = min(1.0, vPxSize);',
    '    covOrg = edge * radialTone * micro * trailFade * subScale;',
    '    float halo = exp(-max(0.0, r) * max(0.0, r) / max(1.0, (orgR + feath * 1.6) * (orgR + feath * 1.6)));',
    '    glowBoost = halo * (0.28 + 0.45 * vDofFactor + min(0.5, vVelLen * 0.06));',
    '  }',
    '  float cov = mix(covOrig, covOrg, uMacro);',
    '  if (cov <= 0.0005 && glowBoost <= 0.001) discard;',
    '  float a = vAlpha * cov;',
    '  if (uIsSand == 0) {',
    '    fragColor = vec4(a * mix(1.0, 0.82, uMacro), 0.0, 0.0, 0.0);',
    '  } else {',
    '    fragColor = vec4(0.0, a, a * vOrg.z, vAlpha * glowBoost * uMacro);',
    '  }',
    '}'
  ].join('\n')

  var FULL_VS = [
    '#version 300 es',
    'precision highp float;',
    'layout(location = 0) in vec2 aCorner;',
    'out vec2 vUv;',
    'void main() {',
    '  vUv = aCorner * 0.5 + 0.5;',
    '  gl_Position = vec4(aCorner, 0.0, 1.0);',
    '}'
  ].join('\n')

  var TRAIL_FS = [
    '#version 300 es',
    'precision highp float;',
    'in vec2 vUv;',
    'uniform sampler2D uCurr;',
    'uniform sampler2D uPrev;',
    'uniform float uDecay;',
    'out vec4 fragColor;',
    'void main() {',
    '  vec4 c = texture(uCurr, vUv);',
    '  vec4 p = texture(uPrev, vUv);',
    '  float pg = p.g * uDecay;',
    '  float outG = max(c.g, pg);',
    '  float outB = c.g >= pg ? c.b : p.b * uDecay;',
    '  float outA = max(c.a, p.a * uDecay);',
    '  fragColor = vec4(c.r, outG, outB, outA);',
    '}'
  ].join('\n')

  var BLOOM_PRE_FS = [
    '#version 300 es',
    'precision highp float;',
    'in vec2 vUv;',
    'uniform sampler2D uSrc;',
    'out vec4 fragColor;',
    'void main() {',
    '  vec4 s = texture(uSrc, vUv);',
    '  float lum = smoothstep(0.14, 0.95, s.g) * s.g + s.a * 0.42;',
    '  fragColor = vec4(lum, s.b, 0.0, 1.0);',
    '}'
  ].join('\n')

  var BLUR_FS = [
    '#version 300 es',
    'precision highp float;',
    'in vec2 vUv;',
    'uniform sampler2D uSrc;',
    'uniform vec2 uStep;',
    'out vec4 fragColor;',
    'void main() {',
    '  vec2 sum = texture(uSrc, vUv).rg * 0.227027;',
    '  sum += (texture(uSrc, vUv + uStep * 1.0).rg + texture(uSrc, vUv - uStep * 1.0).rg) * 0.1945946;',
    '  sum += (texture(uSrc, vUv + uStep * 2.0).rg + texture(uSrc, vUv - uStep * 2.0).rg) * 0.1216216;',
    '  sum += (texture(uSrc, vUv + uStep * 3.0).rg + texture(uSrc, vUv - uStep * 3.0).rg) * 0.054054;',
    '  sum += (texture(uSrc, vUv + uStep * 4.0).rg + texture(uSrc, vUv - uStep * 4.0).rg) * 0.016216;',
    '  fragColor = vec4(sum, 0.0, 1.0);',
    '}'
  ].join('\n')

  var COMP_FS = [
    '#version 300 es',
    'precision highp float;',
    'in vec2 vUv;',
    'uniform sampler2D uAccum;',
    'uniform sampler2D uBloom;',
    'uniform vec3 uBg;',
    'uniform vec3 uInk;',
    'uniform vec3 uWarm;',
    'uniform vec3 uCool;',
    'uniform int uIsDark;',
    'uniform vec2 uPan;',
    'uniform float uZoom;',
    'uniform vec2 uRes;',
    'uniform float uRD;',
    'uniform float uPlateR;',
    'uniform float uMacro;',
    'uniform float uBloomAmt;',
    'uniform float uTexture;',
    'uniform float uFish;',
    'uniform float uTime;',
    'uniform int uTransparentInside;',
    'uniform int uFillOutside;',
    'uniform int uPremultiply;',
    'uniform int uFlipY;',
    'out vec4 fragColor;',
    'float hash21(vec2 p) {',
    '  p = fract(p * vec2(234.34, 435.345));',
    '  p += dot(p, p + 34.23);',
    '  return fract(p.x * p.y);',
    '}',
    'float vnoise(vec2 p) {',
    '  vec2 i = floor(p), f = fract(p);',
    '  vec2 u = f * f * (3.0 - 2.0 * f);',
    '  return mix(mix(hash21(i), hash21(i + vec2(1.0, 0.0)), u.x),',
    '             mix(hash21(i + vec2(0.0, 1.0)), hash21(i + vec2(1.0, 1.0)), u.x), u.y);',
    '}',
    'void main() {',
    '  vec2 uv = vec2(vUv.x, uFlipY == 1 ? 1.0 - vUv.y : vUv.y);',
    '  vec2 ndc = uv * 2.0 - 1.0;',
    '  float minDim = min(uRes.x, uRes.y);',
    '  float pxPerUnit = uRD * minDim * uZoom;',
    '  /* exact inverse of ACCUM_VS fishbowl projection */',
    '  vec2 aspect = uRes / minDim;',
    '  float cornerR = length(aspect);',
    '  vec2 lc = (ndc * aspect) / cornerR;',
    '  float rOut = length(lc);',
    '  float kFish = uFish * 2.35;',
    '  vec2 linNdc = ndc;',
    '  if (kFish > 0.001 && rOut > 0.0001) {',
    '    float rLin = tan(rOut * atan(kFish)) / kFish;',
    '    linNdc = ((lc / rOut) * rLin * cornerR) / aspect;',
    '  }',
    '  vec2 platePos = vec2(',
    '    uPan.x + linNdc.x * (uRes.x / (2.0 * pxPerUnit)),',
    '    uPan.y - linNdc.y * (uRes.y / (2.0 * pxPerUnit))',
    '  );',
    '  float dPlate = length(platePos) - uPlateR;',
    '  float aaPlate = max(1.0 / pxPerUnit, fwidth(dPlate));',
    '  float distPx = dPlate / aaPlate;',
    '  float plateMask = clamp(0.5 - distPx, 0.0, 1.0);',
    '  vec4 acc = texture(uAccum, uv);',
    '  float dustA = clamp(acc.r, 0.0, 1.0);',
    '  float sandA = clamp(acc.g, 0.0, 1.0);',
    '  float bloom = uMacro * uBloomAmt > 0.001 ? texture(uBloom, uv).r : 0.0;',
    '  /* avoid clipping bloom outside plate in macro or opaque fills (REC/JPG) */',
    '  float outerClip = uFillOutside == 1 ? 1.0 : mix(plateMask, 1.0, smoothstep(0.0, 0.15, uMacro));',
    '  float effDustA = dustA * plateMask;',
    '  float effSandA = sandA * outerClip;',
    '  float inkA = effSandA + effDustA * (1.0 - effSandA);',
    '  float glowScale = uIsDark == 1 ? 0.56 : 0.28;',
    '  float glowA = clamp(bloom * uBloomAmt * uMacro * glowScale, 0.0, 0.92) * outerClip;',
    '  float bgMask = uFillOutside == 1 ? 1.0 : plateMask;',
    '  if (bgMask <= 0.0 && inkA <= 0.0005 && glowA <= 0.0005) {',
    '    fragColor = vec4(0.0);',
    '    return;',
    '  }',
    '  float warmW = sandA > 0.002 ? clamp(acc.b / sandA, 0.0, 1.0) : 0.5;',
    '  vec3 poeticInk = mix(uCool, uWarm, warmW);',
    '  vec3 finalInk = mix(uInk, poeticInk, uMacro * (0.45 + 0.55 * uTexture));',
    '  vec3 glowCol = uIsDark == 1 ? mix(uInk, uWarm, 0.35) : finalInk;',
    '  float rimFade = smoothstep(0.0, max(28.0, 0.06 * pxPerUnit), -distPx);',
    '  vec3 plateBg = uBg;',
    '  if (uMacro > 0.001 && uTexture > 0.001 && uTransparentInside == 0) {',
    '    float n1 = vnoise(platePos * 95.0) * 0.65 + vnoise(platePos * 240.0) * 0.35 - 0.5;',
    '    float vignette = 1.0 - 0.045 * dot(ndc, ndc);',
    '    float grainSign = uIsDark == 1 ? 1.0 : -1.0;',
    '    vec3 texBg = clamp(uBg * mix(1.0, vignette, uMacro * uTexture * 0.6) + vec3(n1 * 0.022 * uMacro * uTexture * grainSign), 0.0, 1.0);',
    '    plateBg = mix(uBg, texBg, rimFade);',
    '  }',
    '  vec3 outP = uTransparentInside == 1 ? vec3(0.0) : (plateBg * bgMask);',
    '  float outA = uTransparentInside == 1 ? 0.0 : bgMask;',
    '  if (uFish > 0.01 && rOut > 0.04) {',
    '    vec2 caShift = lc * (uFish * rOut * 0.0042);',
    '    float sR = clamp(texture(uAccum, clamp(uv + caShift, 0.0, 1.0)).g, 0.0, 1.0) * outerClip;',
    '    float sB = clamp(texture(uAccum, clamp(uv - caShift, 0.0, 1.0)).g, 0.0, 1.0) * outerClip;',
    '    vec3 sandRGB = vec3(sR, effSandA, sB);',
    '    vec3 inkRGB = sandRGB + vec3(effDustA) * (1.0 - sandRGB);',
    '    float maxInkA = max(inkA, max(inkRGB.r, inkRGB.b));',
    '    outP = finalInk * inkRGB + outP * (1.0 - inkRGB);',
    '    outA = maxInkA + outA * (1.0 - maxInkA);',
    '  } else {',
    '    outP = finalInk * inkA + outP * (1.0 - inkA);',
    '    outA = inkA + outA * (1.0 - inkA);',
    '  }',
    '  outP = glowCol * glowA + outP * (1.0 - glowA);',
    '  outA = glowA + outA * (1.0 - glowA);',
    '  if (uFish > 0.01 && uIsDark == 1 && uTransparentInside == 0) {',
    '    float bowlShade = 1.0 - 0.16 * uFish * smoothstep(0.35, 1.05, rOut) * rOut;',
    '    outP *= bowlShade;',
    '  }',
    '  if (uTransparentInside == 0 && uMacro > 0.01 && uTexture > 0.01 && rimFade > 0.001) {',
    '    float fg = (hash21(gl_FragCoord.xy + fract(uTime * 17.3) * 193.0) - 0.5) * 0.012 * uMacro * uTexture * rimFade;',
    '    outP = clamp(outP + vec3(fg) * outA, 0.0, outA);',
    '  }',
    '  if (uPremultiply == 1) {',
    '    fragColor = vec4(outP, outA);',
    '  } else {',
    '    fragColor = outA > 0.0005 ? vec4(clamp(outP / outA, 0.0, 1.0), outA) : vec4(0.0);',
    '  }',
    '}'
  ].join('\n')

  function compileShader(gl, type, src) {
    var s = gl.createShader(type)
    gl.shaderSource(s, src)
    gl.compileShader(s)
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) {
      gl.deleteShader(s)
      return null
    }
    return s
  }
  function createProgram(gl, vsSrc, fsSrc) {
    var vs = compileShader(gl, gl.VERTEX_SHADER, vsSrc)
    var fs = compileShader(gl, gl.FRAGMENT_SHADER, fsSrc)
    if (!vs || !fs) return null
    var p = gl.createProgram()
    gl.attachShader(p, vs); gl.attachShader(p, fs)
    gl.linkProgram(p)
    gl.deleteShader(vs); gl.deleteShader(fs)
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) {
      gl.deleteProgram(p)
      return null
    }
    return p
  }
  function createRenderTarget(gl, w, h, linear) {
    var tex = gl.createTexture()
    var filt = linear ? gl.LINEAR : gl.NEAREST
    gl.bindTexture(gl.TEXTURE_2D, tex)
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, filt)
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, filt)
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE)
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE)
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA8, w, h, 0, gl.RGBA, gl.UNSIGNED_BYTE, null)
    var fbo = gl.createFramebuffer()
    gl.bindFramebuffer(gl.FRAMEBUFFER, fbo)
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, tex, 0)
    var ok = gl.checkFramebufferStatus(gl.FRAMEBUFFER) === gl.FRAMEBUFFER_COMPLETE
    gl.bindFramebuffer(gl.FRAMEBUFFER, null)
    gl.bindTexture(gl.TEXTURE_2D, null)
    if (!ok) {
      gl.deleteFramebuffer(fbo); gl.deleteTexture(tex)
      return null
    }
    return { fbo: fbo, tex: tex, w: w, h: h }
  }
  function destroyRT(gl, rt) {
    if (!rt) return
    gl.deleteFramebuffer(rt.fbo)
    gl.deleteTexture(rt.tex)
  }

  function createWebGLRenderer(canvas, eng) {
    var gl = null
    try {
      gl = canvas.getContext('webgl2', {
        alpha: true,
        premultipliedAlpha: true,
        antialias: false,
        depth: false,
        stencil: false,
        preserveDrawingBuffer: false,
      })
    } catch (e) { gl = null }
    if (!gl) return null

    var accumProg = createProgram(gl, ACCUM_VS, ACCUM_FS)
    var trailProg = createProgram(gl, FULL_VS, TRAIL_FS)
    var bloomPreProg = createProgram(gl, FULL_VS, BLOOM_PRE_FS)
    var blurProg = createProgram(gl, FULL_VS, BLUR_FS)
    var compProg = createProgram(gl, FULL_VS, COMP_FS)
    if (!accumProg || !trailProg || !bloomPreProg || !blurProg || !compProg) return null

    var maxTex = Math.min(8192, gl.getParameter(gl.MAX_TEXTURE_SIZE) || 4096)
    var quadVerts = new Float32Array([-1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1])
    var quadBuf = gl.createBuffer()
    gl.bindBuffer(gl.ARRAY_BUFFER, quadBuf)
    gl.bufferData(gl.ARRAY_BUFFER, quadVerts, gl.STATIC_DRAW)

    var blackTex = gl.createTexture()
    gl.bindTexture(gl.TEXTURE_2D, blackTex)
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST)
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST)
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA8, 1, 1, 0, gl.RGBA, gl.UNSIGNED_BYTE, new Uint8Array([0, 0, 0, 0]))
    gl.bindTexture(gl.TEXTURE_2D, null)

    var aCornerLoc = gl.getAttribLocation(accumProg, 'aCorner')
    var aPosLoc = gl.getAttribLocation(accumProg, 'aPos')
    var aAttrLoc = gl.getAttribLocation(accumProg, 'aAttr')
    var aOrgLoc = gl.getAttribLocation(accumProg, 'aOrg')
    var aVelLoc = gl.getAttribLocation(accumProg, 'aVel')
    var aMetaLoc = gl.getAttribLocation(accumProg, 'aMeta')

    var sandVao = gl.createVertexArray()
    gl.bindVertexArray(sandVao)
    gl.bindBuffer(gl.ARRAY_BUFFER, quadBuf)
    gl.enableVertexAttribArray(aCornerLoc)
    gl.vertexAttribPointer(aCornerLoc, 2, gl.FLOAT, false, 0, 0)
    gl.vertexAttribDivisor(aCornerLoc, 0)

    var sandPosBuf = gl.createBuffer()
    gl.bindBuffer(gl.ARRAY_BUFFER, sandPosBuf)
    gl.bufferData(gl.ARRAY_BUFFER, eng.gPos, gl.DYNAMIC_DRAW)
    gl.enableVertexAttribArray(aPosLoc)
    gl.vertexAttribPointer(aPosLoc, 2, gl.FLOAT, false, 0, 0)
    gl.vertexAttribDivisor(aPosLoc, 1)

    var sandAttrBuf = gl.createBuffer()
    gl.bindBuffer(gl.ARRAY_BUFFER, sandAttrBuf)
    gl.bufferData(gl.ARRAY_BUFFER, eng.gAttr, gl.STATIC_DRAW)
    gl.enableVertexAttribArray(aAttrLoc)
    gl.vertexAttribPointer(aAttrLoc, 2, gl.FLOAT, false, 0, 0)
    gl.vertexAttribDivisor(aAttrLoc, 1)

    var sandOrgBuf = gl.createBuffer()
    gl.bindBuffer(gl.ARRAY_BUFFER, sandOrgBuf)
    gl.bufferData(gl.ARRAY_BUFFER, eng.gOrg, gl.STATIC_DRAW)
    gl.enableVertexAttribArray(aOrgLoc)
    gl.vertexAttribPointer(aOrgLoc, 4, gl.FLOAT, false, 0, 0)
    gl.vertexAttribDivisor(aOrgLoc, 1)

    var sandVelBuf = gl.createBuffer()
    gl.bindBuffer(gl.ARRAY_BUFFER, sandVelBuf)
    gl.bufferData(gl.ARRAY_BUFFER, eng.gVel, gl.DYNAMIC_DRAW)
    gl.enableVertexAttribArray(aVelLoc)
    gl.vertexAttribPointer(aVelLoc, 2, gl.FLOAT, false, 0, 0)
    gl.vertexAttribDivisor(aVelLoc, 1)

    var sandMetaBuf = gl.createBuffer()
    gl.bindBuffer(gl.ARRAY_BUFFER, sandMetaBuf)
    gl.bufferData(gl.ARRAY_BUFFER, eng.gMeta, gl.STATIC_DRAW)
    if (aMetaLoc >= 0) {
      gl.enableVertexAttribArray(aMetaLoc)
      gl.vertexAttribPointer(aMetaLoc, 2, gl.FLOAT, false, 0, 0)
      gl.vertexAttribDivisor(aMetaLoc, 1)
    }

    var dustVao = gl.createVertexArray()
    gl.bindVertexArray(dustVao)
    gl.bindBuffer(gl.ARRAY_BUFFER, quadBuf)
    gl.enableVertexAttribArray(aCornerLoc)
    gl.vertexAttribPointer(aCornerLoc, 2, gl.FLOAT, false, 0, 0)
    gl.vertexAttribDivisor(aCornerLoc, 0)

    var dustBuf = gl.createBuffer()
    gl.bindBuffer(gl.ARRAY_BUFFER, dustBuf)
    gl.bufferData(gl.ARRAY_BUFFER, getDustData().interleaved, gl.STATIC_DRAW)
    gl.enableVertexAttribArray(aPosLoc)
    gl.vertexAttribPointer(aPosLoc, 2, gl.FLOAT, false, 32, 0)
    gl.vertexAttribDivisor(aPosLoc, 1)
    gl.enableVertexAttribArray(aAttrLoc)
    gl.vertexAttribPointer(aAttrLoc, 2, gl.FLOAT, false, 32, 8)
    gl.vertexAttribDivisor(aAttrLoc, 1)
    gl.enableVertexAttribArray(aOrgLoc)
    gl.vertexAttribPointer(aOrgLoc, 4, gl.FLOAT, false, 32, 16)
    gl.vertexAttribDivisor(aOrgLoc, 1)
    gl.disableVertexAttribArray(aVelLoc)
    if (aMetaLoc >= 0) gl.disableVertexAttribArray(aMetaLoc)

    var fullVao = gl.createVertexArray()
    gl.bindVertexArray(fullVao)
    gl.bindBuffer(gl.ARRAY_BUFFER, quadBuf)
    gl.enableVertexAttribArray(0)
    gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0)
    gl.bindVertexArray(null)

    var uA = {
      pan: gl.getUniformLocation(accumProg, 'uPan'),
      zoom: gl.getUniformLocation(accumProg, 'uZoom'),
      res: gl.getUniformLocation(accumProg, 'uRes'),
      rd: gl.getUniformLocation(accumProg, 'uRD'),
      macro: gl.getUniformLocation(accumProg, 'uMacro'),
      irreg: gl.getUniformLocation(accumProg, 'uIrreg'),
      soft: gl.getUniformLocation(accumProg, 'uSoft'),
      mb: gl.getUniformLocation(accumProg, 'uMotionBlur'),
      dof: gl.getUniformLocation(accumProg, 'uDof'),
      fish: gl.getUniformLocation(accumProg, 'uFish'),
      time: gl.getUniformLocation(accumProg, 'uTime'),
      shape: gl.getUniformLocation(accumProg, 'uShape'),
      isSand: gl.getUniformLocation(accumProg, 'uIsSand'),
      dustAct: gl.getUniformLocation(accumProg, 'uDustAct'),
      idleMix: gl.getUniformLocation(accumProg, 'uIdleMix'),
      alive: gl.getUniformLocation(accumProg, 'uAlive'),
      idleVel: gl.getUniformLocation(accumProg, 'uIdleVel'),
      tex: gl.getUniformLocation(accumProg, 'uTexture'),
    }
    var uT = {
      curr: gl.getUniformLocation(trailProg, 'uCurr'),
      prev: gl.getUniformLocation(trailProg, 'uPrev'),
      decay: gl.getUniformLocation(trailProg, 'uDecay'),
    }
    var uBP = { src: gl.getUniformLocation(bloomPreProg, 'uSrc') }
    var uBL = {
      src: gl.getUniformLocation(blurProg, 'uSrc'),
      step: gl.getUniformLocation(blurProg, 'uStep'),
    }
    var uC = {
      accum: gl.getUniformLocation(compProg, 'uAccum'),
      bloom: gl.getUniformLocation(compProg, 'uBloom'),
      bg: gl.getUniformLocation(compProg, 'uBg'),
      ink: gl.getUniformLocation(compProg, 'uInk'),
      warm: gl.getUniformLocation(compProg, 'uWarm'),
      cool: gl.getUniformLocation(compProg, 'uCool'),
      isDark: gl.getUniformLocation(compProg, 'uIsDark'),
      pan: gl.getUniformLocation(compProg, 'uPan'),
      zoom: gl.getUniformLocation(compProg, 'uZoom'),
      res: gl.getUniformLocation(compProg, 'uRes'),
      rd: gl.getUniformLocation(compProg, 'uRD'),
      plateR: gl.getUniformLocation(compProg, 'uPlateR'),
      macro: gl.getUniformLocation(compProg, 'uMacro'),
      bloomAmt: gl.getUniformLocation(compProg, 'uBloomAmt'),
      tex: gl.getUniformLocation(compProg, 'uTexture'),
      fish: gl.getUniformLocation(compProg, 'uFish'),
      time: gl.getUniformLocation(compProg, 'uTime'),
      trans: gl.getUniformLocation(compProg, 'uTransparentInside'),
      fillOut: gl.getUniformLocation(compProg, 'uFillOutside'),
      premult: gl.getUniformLocation(compProg, 'uPremultiply'),
      flipY: gl.getUniformLocation(compProg, 'uFlipY'),
    }

    var accumRT = null, trailA = null, trailB = null, bloomA = null, bloomB = null
    var trailValid = false, lastCam = { zoom: -1, panX: 0, panY: 0, macro: -1, fish: -1 }

    function ensureTargets(W, H) {
      if (!accumRT || accumRT.w !== W || accumRT.h !== H) {
        destroyRT(gl, accumRT); destroyRT(gl, trailA); destroyRT(gl, trailB)
        destroyRT(gl, bloomA); destroyRT(gl, bloomB)
        accumRT = createRenderTarget(gl, W, H, true)
        trailA = createRenderTarget(gl, W, H, true)
        trailB = createRenderTarget(gl, W, H, true)
        var bw = Math.max(64, W >> 2), bh = Math.max(64, H >> 2)
        bloomA = createRenderTarget(gl, bw, bh, true)
        bloomB = createRenderTarget(gl, bw, bh, true)
        trailValid = false
      }
      return accumRT && trailA && trailB && bloomA && bloomB
    }

    function runBloom(srcTex, bA, bB) {
      gl.disable(gl.BLEND)
      gl.bindVertexArray(fullVao)

      gl.bindFramebuffer(gl.FRAMEBUFFER, bA.fbo)
      gl.viewport(0, 0, bA.w, bA.h)
      gl.useProgram(bloomPreProg)
      gl.activeTexture(gl.TEXTURE0)
      gl.bindTexture(gl.TEXTURE_2D, srcTex)
      gl.uniform1i(uBP.src, 0)
      gl.drawArrays(gl.TRIANGLES, 0, 6)

      gl.bindFramebuffer(gl.FRAMEBUFFER, bB.fbo)
      gl.viewport(0, 0, bB.w, bB.h)
      gl.useProgram(blurProg)
      gl.bindTexture(gl.TEXTURE_2D, bA.tex)
      gl.uniform1i(uBL.src, 0)
      gl.uniform2f(uBL.step, 2.2 / bA.w, 0)
      gl.drawArrays(gl.TRIANGLES, 0, 6)

      gl.bindFramebuffer(gl.FRAMEBUFFER, bA.fbo)
      gl.viewport(0, 0, bA.w, bA.h)
      gl.bindTexture(gl.TEXTURE_2D, bB.tex)
      gl.uniform2f(uBL.step, 0, 2.2 / bA.h)
      gl.drawArrays(gl.TRIANGLES, 0, 6)

      gl.bindFramebuffer(gl.FRAMEBUFFER, bB.fbo)
      gl.bindTexture(gl.TEXTURE_2D, bA.tex)
      gl.uniform2f(uBL.step, 4.2 / bA.w, 0)
      gl.drawArrays(gl.TRIANGLES, 0, 6)

      gl.bindFramebuffer(gl.FRAMEBUFFER, bA.fbo)
      gl.bindTexture(gl.TEXTURE_2D, bB.tex)
      gl.uniform2f(uBL.step, 0, 4.2 / bA.h)
      gl.drawArrays(gl.TRIANGLES, 0, 6)

      gl.bindVertexArray(null)
    }

    var dustActArr = new Float32Array(6)
    function drawPipeline(accTarget, bA, bB, outFbo, W, H, transparentInside, view, premultiply, flipY, useLiveTrails, fillOutside) {
      if (eng.posDirty) {
        gl.bindBuffer(gl.ARRAY_BUFFER, sandPosBuf)
        gl.bufferSubData(gl.ARRAY_BUFFER, 0, eng.gPos)
        gl.bindBuffer(gl.ARRAY_BUFFER, sandVelBuf)
        gl.bufferSubData(gl.ARRAY_BUFFER, 0, eng.gVel)
        eng.posDirty = false
      }
      var m = eng.macro
      var macroMix = eng.computeMacroMix(view.zoom)
      var shapeId = eng.shape === 'circle' ? 1 : 0

      gl.bindFramebuffer(gl.FRAMEBUFFER, accTarget.fbo)
      gl.viewport(0, 0, W, H)
      gl.disable(gl.DEPTH_TEST)
      gl.clearColor(0, 0, 0, 0)
      gl.clear(gl.COLOR_BUFFER_BIT)
      gl.enable(gl.BLEND)
      gl.blendEquation(gl.FUNC_ADD)
      gl.blendFunc(gl.ONE, gl.ONE)

      gl.useProgram(accumProg)
      gl.uniform2f(uA.pan, view.panX, view.panY)
      gl.uniform1f(uA.zoom, view.zoom)
      gl.uniform2f(uA.res, W, H)
      gl.uniform1f(uA.rd, RD)
      gl.uniform1f(uA.macro, macroMix)
      gl.uniform1f(uA.irreg, m.irregularity)
      gl.uniform1f(uA.soft, m.softness)
      gl.uniform1f(uA.mb, m.motionBlur)
      gl.uniform1f(uA.dof, m.dof)
      gl.uniform1f(uA.fish, m.fishbowl)
      gl.uniform1f(uA.time, eng.clock)
      gl.uniform1i(uA.shape, shapeId)
      gl.uniform1f(uA.tex, m.texture)
      gl.uniform1f(uA.idleMix, eng.idleMix)
      gl.uniform1f(uA.alive, m.alive)
      gl.uniform1f(uA.idleVel, useLiveTrails ? eng.idleVelScale : 0)

      dustActArr[0] = eng.sm.skin
      for (var dk = 0; dk < 5; dk++) dustActArr[dk + 1] = eng.sm.f[dk]
      gl.uniform1fv(uA.dustAct, dustActArr)

      if (eng.dust) {
        gl.uniform1i(uA.isSand, 0)
        gl.bindVertexArray(dustVao)
        gl.vertexAttrib2f(aVelLoc, 0, 0)
        if (aMetaLoc >= 0) gl.vertexAttrib2f(aMetaLoc, -1, 0)
        gl.drawArraysInstanced(gl.TRIANGLES, 0, 6, DUST_N)
      }
      gl.uniform1i(uA.isSand, 1)
      gl.bindVertexArray(sandVao)
      gl.drawArraysInstanced(gl.TRIANGLES, 0, 6, NP)

      var activeTex = accTarget.tex
      if (useLiveTrails) {
        var camMoved =
          Math.abs(view.zoom - lastCam.zoom) > 1e-4 ||
          Math.abs(view.panX - lastCam.panX) > 1e-4 ||
          Math.abs(view.panY - lastCam.panY) > 1e-4 ||
          Math.abs(macroMix - lastCam.macro) > 0.02 ||
          Math.abs(m.fishbowl - lastCam.fish) > 1e-3
        lastCam.zoom = view.zoom; lastCam.panX = view.panX; lastCam.panY = view.panY; lastCam.macro = macroMix; lastCam.fish = m.fishbowl
        var decay = macroMix * m.trails * 0.82
        if (camMoved || decay < 0.01) {
          trailValid = false
        }
        if (decay >= 0.01) {
          gl.disable(gl.BLEND)
          gl.bindFramebuffer(gl.FRAMEBUFFER, trailB.fbo)
          gl.viewport(0, 0, W, H)
          gl.useProgram(trailProg)
          gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, accTarget.tex); gl.uniform1i(uT.curr, 0)
          gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, trailValid ? trailA.tex : accTarget.tex); gl.uniform1i(uT.prev, 1)
          gl.uniform1f(uT.decay, trailValid ? decay : 0)
          gl.bindVertexArray(fullVao)
          gl.drawArrays(gl.TRIANGLES, 0, 6)
          gl.bindVertexArray(null)
          var sw = trailA; trailA = trailB; trailB = sw
          trailValid = true
          activeTex = trailA.tex
        }
      }

      var bloomTex = blackTex
      if (macroMix * m.bloom > 0.005 && bA && bB) {
        runBloom(activeTex, bA, bB)
        bloomTex = bA.tex
      }

      gl.bindFramebuffer(gl.FRAMEBUFFER, outFbo)
      gl.viewport(0, 0, W, H)
      gl.disable(gl.BLEND)
      gl.clearColor(0, 0, 0, 0)
      gl.clear(gl.COLOR_BUFFER_BIT)

      gl.useProgram(compProg)
      gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, activeTex); gl.uniform1i(uC.accum, 0)
      gl.activeTexture(gl.TEXTURE1); gl.bindTexture(gl.TEXTURE_2D, bloomTex); gl.uniform1i(uC.bloom, 1)
      gl.uniform3fv(uC.bg, eng.theme.bgRGB)
      gl.uniform3fv(uC.ink, eng.theme.inkRGB)
      gl.uniform3fv(uC.warm, eng.theme.warmRGB)
      gl.uniform3fv(uC.cool, eng.theme.coolRGB)
      gl.uniform1i(uC.isDark, eng.theme.isDark)
      gl.uniform2f(uC.pan, view.panX, view.panY)
      gl.uniform1f(uC.zoom, view.zoom)
      gl.uniform2f(uC.res, W, H)
      gl.uniform1f(uC.rd, RD)
      gl.uniform1f(uC.plateR, R_PLATE)
      gl.uniform1f(uC.macro, macroMix)
      gl.uniform1f(uC.bloomAmt, m.bloom)
      gl.uniform1f(uC.tex, m.texture)
      gl.uniform1f(uC.fish, m.fishbowl)
      gl.uniform1f(uC.time, eng.clock)
      gl.uniform1i(uC.trans, transparentInside ? 1 : 0)
      gl.uniform1i(uC.fillOut, fillOutside ? 1 : 0)
      gl.uniform1i(uC.premult, premultiply ? 1 : 0)
      gl.uniform1i(uC.flipY, flipY ? 1 : 0)

      gl.bindVertexArray(fullVao)
      gl.drawArrays(gl.TRIANGLES, 0, 6)
      gl.bindVertexArray(null)
    }

    return {
      kind: 'webgl2',
      maxSize: maxTex,
      resetTrails: function () { trailValid = false },
      render: function (W, H, transparentInside, view, fillOutside) {
        if (!ensureTargets(W, H)) return
        drawPipeline(accumRT, bloomA, bloomB, null, W, H, transparentInside, view, true, false, true, !!fillOutside)
      },
      exportImage: function (W, H, transparentInside, view, mime, quality, bg) {
        var w = cl(Math.round(W), 64, Math.min(4096, maxTex))
        var h = cl(Math.round(H), 64, Math.min(4096, maxTex))
        var aRT = createRenderTarget(gl, w, h, true)
        var oRT = createRenderTarget(gl, w, h, false)
        var bw = Math.max(64, w >> 2), bh = Math.max(64, h >> 2)
        var b1 = createRenderTarget(gl, bw, bh, true)
        var b2 = createRenderTarget(gl, bw, bh, true)
        if (!aRT || !oRT) {
          destroyRT(gl, aRT); destroyRT(gl, oRT); destroyRT(gl, b1); destroyRT(gl, b2)
          return exportImage2D(eng, w, h, transparentInside, view, mime, quality, bg)
        }
        drawPipeline(aRT, b1, b2, oRT.fbo, w, h, transparentInside, view, false, true, false, mime === 'image/jpeg')
        var pixels = new Uint8Array(w * h * 4)
        gl.bindFramebuffer(gl.FRAMEBUFFER, oRT.fbo)
        gl.readPixels(0, 0, w, h, gl.RGBA, gl.UNSIGNED_BYTE, pixels)
        gl.bindFramebuffer(gl.FRAMEBUFFER, null)
        destroyRT(gl, aRT); destroyRT(gl, oRT); destroyRT(gl, b1); destroyRT(gl, b2)

        var tmp = document.createElement('canvas')
        tmp.width = w; tmp.height = h
        var c2 = tmp.getContext('2d')
        c2.putImageData(new ImageData(new Uint8ClampedArray(pixels.buffer), w, h), 0, 0)
        return finalizeExportCanvas(tmp, eng, mime, quality, bg)
      },
      destroy: function () {
        destroyRT(gl, accumRT); destroyRT(gl, trailA); destroyRT(gl, trailB)
        destroyRT(gl, bloomA); destroyRT(gl, bloomB)
        accumRT = trailA = trailB = bloomA = bloomB = null
        gl.deleteTexture(blackTex)
        gl.deleteVertexArray(sandVao); gl.deleteVertexArray(dustVao); gl.deleteVertexArray(fullVao)
        gl.deleteBuffer(quadBuf); gl.deleteBuffer(sandPosBuf); gl.deleteBuffer(sandAttrBuf)
        gl.deleteBuffer(sandOrgBuf); gl.deleteBuffer(sandVelBuf); gl.deleteBuffer(sandMetaBuf); gl.deleteBuffer(dustBuf)
        gl.deleteProgram(accumProg); gl.deleteProgram(trailProg)
        gl.deleteProgram(bloomPreProg); gl.deleteProgram(blurProg); gl.deleteProgram(compProg)
      },
    }
  }

  function render2D(ctx, eng, W, H, transparentInside, view, fillOutside) {
    var minDim = Math.min(W, H), Rp = RD * minDim * view.zoom
    var cx = W / 2 - view.panX * Rp, cy = H / 2 - view.panY * Rp
    var plateR = Rp * R_PLATE, shape = eng.shape
    var macroMix = eng.computeMacroMix(view.zoom)
    var useCircle = shape === 'circle'
    ctx.save()
    ctx.clearRect(0, 0, W, H)
    if (fillOutside && !transparentInside) {
      ctx.fillStyle = eng.theme.bg
      ctx.fillRect(0, 0, W, H)
    } else {
      ctx.beginPath()
      ctx.arc(cx, cy, plateR, 0, P * 2)
      if (!transparentInside) {
        ctx.fillStyle = eng.theme.bg
        ctx.fill()
      }
      ctx.clip()
    }

    ctx.fillStyle = eng.theme.inkHex
    if (eng.dust) {
      var dust = getDustData(), ds = DUST_SIZE_NORM * Rp, dhs = ds / 2
      var buckets = [[], [], [], []], dAlphas = [0.07, 0.1, 0.13, 0.16]
      var aMinD = 14 / 255, aSpanD = 30 / 255
      for (var n = 0; n < DUST_N; n++) {
        var dx = cx + dust.x[n] * Rp, dy = cy + dust.y[n] * Rp
        if (dx < -ds || dy < -ds || dx > W + ds || dy > H + ds) continue
        var bi = Math.min(3, Math.floor(((dust.a[n] - aMinD) / aSpanD) * 4))
        buckets[bi].push(dx, dy)
      }
      for (var b = 0; b < 4; b++) {
        var arr = buckets[b]
        if (!arr.length) continue
        ctx.globalAlpha = dAlphas[b]
        ctx.beginPath()
        for (var j = 0; j < arr.length; j += 2) {
          if (useCircle) { ctx.moveTo(arr[j] + dhs, arr[j + 1]); ctx.arc(arr[j], arr[j + 1], dhs, 0, P * 2) }
          else ctx.rect(arr[j] - dhs, arr[j + 1] - dhs, ds, ds)
        }
        ctx.fill()
      }
    }

    var vx = eng.vx, vy = eng.vy, gs = eng.gs, ga = eng.ga, gOrg = eng.gOrg
    var sizes = GRAIN_SIZE_NORM.map(function (sn) { return sn * Rp })
    for (var i = 0; i < NP; i++) {
      var sc = gs[i], mult = macroMix > 0.01 ? (1 + macroMix * (gOrg[i * 4] - 1) * eng.macro.irregularity) : 1
      var sz = sizes[sc] * mult, hs = sz / 2
      var gx = cx + vx[i] * Rp, gy = cy + vy[i] * Rp
      if (gx < -sz || gy < -sz || gx > W + sz || gy > H + sz) continue
      ctx.globalAlpha = ga[i] * GRAIN_ALPHA_SCALE
      if (useCircle) {
        ctx.beginPath()
        ctx.arc(gx, gy, hs, 0, P * 2)
        ctx.fill()
      } else {
        ctx.fillRect(gx - hs, gy - hs, sz, sz)
      }
    }
    ctx.restore()
  }

  function finalizeExportCanvas(src, eng, mime, quality, bg) {
    if (mime === 'image/jpeg') {
      var flat = document.createElement('canvas')
      flat.width = src.width; flat.height = src.height
      var fx = flat.getContext('2d')
      fx.fillStyle = bg || eng.theme.bg
      fx.fillRect(0, 0, flat.width, flat.height)
      fx.drawImage(src, 0, 0)
      var q = quality != null ? cl(+quality, 0.1, 1) : 0.95
      return new Promise(function (res) { flat.toBlob(res, 'image/jpeg', q) })
    }
    return new Promise(function (res) { src.toBlob(res, 'image/png') })
  }

  function exportImage2D(eng, w, h, transparentInside, view, mime, quality, bg) {
    var tmp = document.createElement('canvas')
    tmp.width = w; tmp.height = h
    var c2 = tmp.getContext('2d')
    render2D(c2, eng, w, h, transparentInside, view)
    return finalizeExportCanvas(tmp, eng, mime, quality, bg)
  }

  function create2DRenderer(canvas, eng) {
    var ctx = canvas.getContext('2d')
    return {
      kind: '2d',
      maxSize: 4096,
      resetTrails: function () {},
      render: function (W, H, transparentInside, view, fillOutside) {
        render2D(ctx, eng, W, H, transparentInside, view, !!fillOutside)
      },
      exportImage: function (W, H, transparentInside, view, mime, quality, bg) {
        return exportImage2D(eng, cl(Math.round(W), 64, 4096), cl(Math.round(H), 64, 4096), transparentInside, view, mime, quality, bg)
      },
      destroy: function () {},
    }
  }

  function readValues(src, into) {
    if (!src) return
    for (var k = 0; k < 5; k++) {
      var names = SLICES[k]
      for (var j = 0; j < names.length; j++) if (src[names[j]] != null) into.f[k] = clamp01(src[names[j]])
    }
    if (src.skin != null) into.skin = clamp01(src.skin)
  }

  function pickRecorderMime() {
    if (typeof MediaRecorder === 'undefined') return null
    var candidates = [
      { mime: 'video/mp4;codecs=avc1.640028', ext: 'mp4' },
      { mime: 'video/mp4;codecs=avc1.42E01E', ext: 'mp4' },
      { mime: 'video/mp4', ext: 'mp4' },
      { mime: 'video/webm;codecs=vp9', ext: 'webm' },
      { mime: 'video/webm;codecs=vp8', ext: 'webm' },
      { mime: 'video/webm', ext: 'webm' },
    ]
    for (var i = 0; i < candidates.length; i++) {
      if (MediaRecorder.isTypeSupported(candidates[i].mime)) return candidates[i]
    }
    return { mime: '', ext: 'webm' }
  }

  function mount(canvas, options) {
    options = options || {}
    var eng = new Engine(options.tone || 'dark')
    if (options.smoothing != null) eng.smooth = +options.smoothing
    if (options.shape === 'circle' || options.shape === 'square') eng.shape = options.shape
    if (options.dust != null) eng.dust = !!options.dust
    if (options.macroMode === 'on' || options.macroMode === 'off' || options.macroMode === 'auto') {
      eng.macroMode = options.macroMode
    }
    if (options.macro) {
      for (var mk in eng.macro) if (options.macro[mk] != null) eng.macro[mk] = clamp01(options.macro[mk])
    }
    readValues(options.values, eng.target)
    eng.sm.skin = eng.target.skin; eng.sm.f = eng.target.f.slice()
    eng.seed()

    var transparentInside = !!options.transparentInside
    var fillOutside = !!options.fillOutside
    var renderer = options.renderer === '2d' ? create2DRenderer(canvas, eng) : (createWebGLRenderer(canvas, eng) || create2DRenderer(canvas, eng))
    var maxSize = Math.min(options.maxSize > 0 ? +options.maxSize : 4096, renderer.maxSize)
    var smoothCam = options.smoothCamera != null ? !!options.smoothCamera : !!options.interactive
    var view = { zoom: 1, panX: 0, panY: 0 }
    var rView = { zoom: 1, panX: 0, panY: 0 }
    var onViewChange = typeof options.onViewChange === 'function' ? options.onViewChange : null
    var raf = 0, last = 0, running = true, frozen = false, W = 0, H = 0, destroyed = false
    var canGpuIdle = renderer.kind === 'webgl2'
    var gpuIdle = canGpuIdle
    var lastLiveInput = -10
    var settleWait = 4.2
    var idleVelClean = true
    if (gpuIdle) eng.idleMix = 1

    function clampViewObj(v) {
      v.zoom = cl(v.zoom, MIN_ZOOM, MAX_ZOOM)
      var maxPan = Math.max(0, 1.15 * (1 - 1 / Math.max(1, v.zoom)))
      v.panX = cl(v.panX, -maxPan, maxPan)
      v.panY = cl(v.panY, -maxPan, maxPan)
    }
    var camAnim = null
    function evalEasing(name, t) {
      t = cl(t, 0, 1)
      if (name === 'linear') return t
      if (name === 'easeIn') return t * t * t
      if (name === 'easeOut') return 1 - Math.pow(1 - t, 3)
      return t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2
    }
    function stopCamAnim() {
      camAnim = null
    }
    function stepCamAnim(dt) {
      if (!camAnim) return false
      camAnim.elapsed += dt
      var rawT = camAnim.duration > 0.001 ? cl(camAnim.elapsed / camAnim.duration, 0, 1) : 1
      var e = evalEasing(camAnim.easing, rawT)
      var zA = cl(camAnim.from.zoom, MIN_ZOOM, MAX_ZOOM)
      var zB = cl(camAnim.to.zoom, MIN_ZOOM, MAX_ZOOM)
      var z = Math.exp(Math.log(zA) + (Math.log(zB) - Math.log(zA)) * e)
      var invA = 1 / zA, invB = 1 / zB, invZ = 1 / z
      var panT = Math.abs(invB - invA) > 1e-4 ? cl((invZ - invA) / (invB - invA), 0, 1) : e
      var px = camAnim.from.panX + (camAnim.to.panX - camAnim.from.panX) * panT
      var py = camAnim.from.panY + (camAnim.to.panY - camAnim.from.panY) * panT
      view.zoom = rView.zoom = z
      view.panX = rView.panX = px
      view.panY = rView.panY = py
      clampViewObj(view); clampViewObj(rView)
      notifyView()
      if (camAnim.onProgress) camAnim.onProgress(rawT)
      if (rawT >= 1) {
        var doneCb = camAnim.onDone
        camAnim = null
        if (doneCb) doneCb()
      }
      return true
    }

    var BAKE_Q = 30000, BAKE_INV_Q = 1 / BAKE_Q
    var bakedCache = null, bakingPromise = null
    var bakedPlay = {
      active: false, dir: 'fwd', playing: false, progress: 0, speed: 1,
      clipDuration: 4.5, startSec: 0, endSec: 4.5, elapsed: 0,
      hasWindow: false, reachedEnd: false,
      onUpdate: null, onDone: null,
    }

    function applyBakedAt(dir, progress, zeroVel) {
      if (!bakedCache) return
      var track = dir === 'bwd' ? bakedCache.bwd : bakedCache.fwd
      var nKf = track.pos.length
      var tNorm = dir === 'rev' ? (1 - cl(progress, 0, 1)) : cl(progress, 0, 1)
      var fIdx = tNorm * (nKf - 1)
      var k0 = Math.floor(fIdx), k1 = Math.min(nKf - 1, k0 + 1), frac = fIdx - k0
      var a0 = track.pos[k0], a1 = track.pos[k1]
      var vx = eng.vx, vy = eng.vy, svx = eng.svx, svy = eng.svy, gp = eng.gPos, gv = eng.gVel
      for (var i = 0; i < NP; i++) {
        var o = i * 2
        var prevX = vx[i], prevY = vy[i]
        var nx = (a0[o] + (a1[o] - a0[o]) * frac) * BAKE_INV_Q
        var ny = (a0[o + 1] + (a1[o + 1] - a0[o + 1]) * frac) * BAKE_INV_Q
        vx[i] = nx; vy[i] = ny
        gp[o] = nx; gp[o + 1] = ny
        if (zeroVel) {
          svx[i] = 0; svy[i] = 0; gv[o] = 0; gv[o + 1] = 0
        } else {
          var dx = nx - prevX, dy = ny - prevY
          var nvx = svx[i] * 0.28 + dx * 0.72, nvy = svy[i] * 0.28 + dy * 0.72
          svx[i] = nvx; svy[i] = nvy
          gv[o] = nvx; gv[o + 1] = nvy
        }
      }
      var s0 = k0 * 6, s1 = k1 * 6, smArr = track.sm
      eng.sm.skin = smArr[s0] + (smArr[s1] - smArr[s0]) * frac
      for (var sk = 0; sk < 5; sk++) {
        eng.sm.f[sk] = smArr[s0 + 1 + sk] + (smArr[s1 + 1 + sk] - smArr[s0 + 1 + sk]) * frac
      }
      eng.posDirty = true
    }

    function enterGpuIdle() {
      if (!canGpuIdle) return
      gpuIdle = true
      idleVelClean = false
    }
    function wakeLiveCpu(deltaHint) {
      gpuIdle = false
      lastLiveInput = eng.clock
      settleWait = deltaHint != null && deltaHint < 0.18 ? 1.4 : 3.5
      idleVelClean = false
    }
    function exitBakedToLive(preferGpuIdle) {
      if (!bakedPlay.active) return
      bakedPlay.active = false
      bakedPlay.playing = false
      for (var i = 0; i < NP; i++) {
        if (eng.pz[i] !== 0) { eng.px[i] = eng.vx[i]; eng.py[i] = eng.vy[i] }
      }
      eng.target.skin = eng.sm.skin
      eng.target.f = eng.sm.f.slice()
      eng.lastChange = [eng.clock, eng.clock, eng.clock]
      if (preferGpuIdle && canGpuIdle) enterGpuIdle()
      else wakeLiveCpu()
    }

    function bakeResetMax(opts) {
      opts = opts || {}
      if (bakedCache && !opts.force) return Promise.resolve(bakedCache)
      if (bakingPromise && !opts.force) return bakingPromise
      var duration = opts.duration > 0 ? +opts.duration : 4.5
      var kfFps = opts.kfFps > 0 ? Math.round(opts.kfFps) : 28
      var nKf = Math.max(30, Math.round(duration * kfFps)) + 1
      var subSteps = opts.subSteps > 0 ? Math.round(opts.subSteps) : 1
      var stepDt = duration / ((nKf - 1) * subSteps)
      var onProgress = typeof opts.onProgress === 'function' ? opts.onProgress : null

      var bEng = new Engine('dark')
      bEng.pz.set(eng.pz); bEng.EG.set(eng.EG); bEng.EW.set(eng.EW)
      bEng.RL.set(eng.RL); bEng.GO.set(eng.GO); bEng.HX.set(eng.HX); bEng.HY.set(eng.HY)
      bEng.px.set(eng.px); bEng.py.set(eng.py)
      for (var bi = 0; bi < NP; bi++) {
        if (bEng.pz[bi] !== 0 && !bEng.EG[bi]) { bEng.px[bi] = bEng.HX[bi]; bEng.py[bi] = bEng.HY[bi] }
      }
      bEng.smooth = eng.smooth
      readValues(PROFILES.reset, bEng.target)
      bEng.sm.skin = bEng.target.skin; bEng.sm.f = bEng.target.f.slice()
      bEng.placeRest()

      var fwdPos = new Array(nKf), fwdSm = new Float32Array(nKf * 6)
      var bwdPos = new Array(nKf), bwdSm = new Float32Array(nKf * 6)

      function captureKf(posArr, smArr, idx) {
        var buf = new Int16Array(NP * 2), vx = bEng.vx, vy = bEng.vy
        for (var i = 0; i < NP; i++) {
          buf[i * 2] = Math.round(cl(vx[i], -1.09, 1.09) * BAKE_Q)
          buf[i * 2 + 1] = Math.round(cl(vy[i], -1.09, 1.09) * BAKE_Q)
        }
        posArr[idx] = buf
        var so = idx * 6
        smArr[so] = bEng.sm.skin
        for (var k = 0; k < 5; k++) smArr[so + 1 + k] = bEng.sm.f[k]
      }

      captureKf(fwdPos, fwdSm, 0)
      readValues(PROFILES.max, bEng.target)
      var phase = 0, kf = 1, totalKfs = (nKf - 1) * 2, doneKfs = 0

      bakingPromise = new Promise(function (resolve) {
        function chunk() {
          if (destroyed) { bakingPromise = null; resolve(null); return }
          var batchEnd = Math.min(nKf, kf + 6)
          while (kf < batchEnd) {
            for (var s = 0; s < subSteps; s++) bEng.step(stepDt)
            if (phase === 0) captureKf(fwdPos, fwdSm, kf)
            else captureKf(bwdPos, bwdSm, kf)
            kf++; doneKfs++
          }
          if (onProgress) onProgress(doneKfs / totalKfs)
          if (kf < nKf) {
            setTimeout(chunk, 0)
          } else if (phase === 0) {
            phase = 1
            captureKf(bwdPos, bwdSm, 0)
            readValues(PROFILES.reset, bEng.target)
            kf = 1
            setTimeout(chunk, 0)
          } else {
            bakedCache = {
              duration: duration,
              nKf: nKf,
              fwd: { pos: fwdPos, sm: fwdSm },
              bwd: { pos: bwdPos, sm: bwdSm },
            }
            bakingPromise = null
            resolve(bakedCache)
          }
        }
        setTimeout(chunk, 0)
      })
      return bakingPromise
    }
    var updateCursor = function () {}
    function notifyView() {
      updateCursor()
      if (onViewChange) {
        onViewChange({
          zoom: rView.zoom,
          panX: rView.panX,
          panY: rView.panY,
          targetZoom: view.zoom,
          macroMix: eng.computeMacroMix(rView.zoom),
        })
      }
    }
    function size() {
      var r = canvas.getBoundingClientRect()
      var vvScale = (typeof window !== 'undefined' && window.visualViewport && window.visualViewport.scale) || 1
      var dpr = ((typeof window !== 'undefined' && window.devicePixelRatio) || 1) * vvScale
      var cw = r.width || canvas.width || 64
      var ch = r.height || canvas.height || cw
      var w = Math.max(64, Math.min(maxSize, Math.round(cw * dpr)))
      var h = Math.max(64, Math.min(maxSize, Math.round(ch * dpr)))
      if (w !== W || h !== H) { W = w; H = h; canvas.width = W; canvas.height = H }
    }
    function stepCamera(dt) {
      if (!smoothCam) {
        rView.zoom = view.zoom; rView.panX = view.panX; rView.panY = view.panY
        return
      }
      var k = 1 - Math.exp(-dt * 12)
      var dz = view.zoom - rView.zoom, dx = view.panX - rView.panX, dy = view.panY - rView.panY
      if (Math.abs(dz) > 1e-4 || Math.abs(dx) > 1e-5 || Math.abs(dy) > 1e-5) {
        rView.zoom += dz * k
        rView.panX += dx * k
        rView.panY += dy * k
        notifyView()
      } else if (rView.zoom !== view.zoom || rView.panX !== view.panX || rView.panY !== view.panY) {
        rView.zoom = view.zoom; rView.panX = view.panX; rView.panY = view.panY
        notifyView()
      }
    }
    var activeRec = null
    function renderNow() {
      if (destroyed) return
      size()
      renderer.render(W, H, transparentInside, rView, fillOutside || !!activeRec)
    }
    function frame(now) {
      if (!running || destroyed) return
      var dt = last ? Math.min(0.1, (now - last) / 1000) : 1 / 60
      last = now
      eng.idleVelScale = frozen ? 0 : 1
      if (!frozen) {
        if (bakedPlay.active && bakedCache) {
          eng.clock += dt
          if (bakedPlay.playing) {
            var clipDur = Math.max(0.05, bakedPlay.clipDuration)
            var sSec = bakedPlay.startSec
            var eSec = bakedPlay.endSec
            var span = Math.max(0.05, eSec - sSec)
            bakedPlay.elapsed += bakedPlay.hasWindow ? dt : (dt * bakedPlay.speed)
            var el = bakedPlay.elapsed
            if (el >= clipDur) {
              bakedPlay.elapsed = clipDur
              bakedPlay.progress = 1
              if (!bakedPlay.reachedEnd) {
                applyBakedAt(bakedPlay.dir, 1, false)
                bakedPlay.reachedEnd = true
              }
              exitBakedToLive(true)
              if (bakedPlay.onUpdate) bakedPlay.onUpdate(1, false, clipDur, clipDur)
              if (bakedPlay.onDone) bakedPlay.onDone()
            } else if (el < sSec) {
              bakedPlay.progress = 0
              if (canGpuIdle) {
                var leadFade = sSec > 0.2 ? (1 - smoothstep(sSec - 0.18, sSec, el) * 0.65) : 0.35
                eng.idleMix += (leadFade - eng.idleMix) * (1 - Math.exp(-dt * 12))
              } else {
                eng.idleMix = 0
              }
              if (bakedPlay.onUpdate) bakedPlay.onUpdate(0, true, el, clipDur)
            } else if (el < eSec) {
              var p = cl((el - sSec) / span, 0, 1)
              bakedPlay.progress = p
              if (canGpuIdle) {
                var inMix = sSec > 0.01 ? (1 - smoothstep(0, 0.08, p)) * 0.35 : 0
                var outMix = smoothstep(0.88, 1.0, p) * 0.45
                eng.idleMix = Math.max(inMix, outMix)
              } else {
                eng.idleMix = 0
              }
              applyBakedAt(bakedPlay.dir, p, false)
              if (bakedPlay.onUpdate) bakedPlay.onUpdate(p, true, el, clipDur)
            } else {
              bakedPlay.progress = 1
              if (!bakedPlay.reachedEnd) {
                applyBakedAt(bakedPlay.dir, 1, false)
                bakedPlay.reachedEnd = true
              }
              if (canGpuIdle && eng.idleMix < 1) {
                eng.idleMix += (1 - eng.idleMix) * (1 - Math.exp(-dt * 5.5))
                if (eng.idleMix > 0.998) eng.idleMix = 1
              }
              var gvT = eng.gVel, svxT = eng.svx, svyT = eng.svy, anyVelT = false
              for (var vt = 0; vt < NP; vt++) {
                if (Math.abs(svxT[vt]) > 1e-6 || Math.abs(svyT[vt]) > 1e-6) {
                  svxT[vt] *= 0.65; svyT[vt] *= 0.65
                  gvT[vt * 2] = svxT[vt]; gvT[vt * 2 + 1] = svyT[vt]
                  anyVelT = true
                }
              }
              if (anyVelT) eng.posDirty = true
              if (bakedPlay.onUpdate) bakedPlay.onUpdate(1, true, el, clipDur)
            }
          } else {
            eng.idleMix = 0
            var gv = eng.gVel, svx = eng.svx, svy = eng.svy, anyVel = false
            for (var vi = 0; vi < NP; vi++) {
              if (Math.abs(svx[vi]) > 1e-6 || Math.abs(svy[vi]) > 1e-6) {
                svx[vi] *= 0.5; svy[vi] *= 0.5
                gv[vi * 2] = svx[vi]; gv[vi * 2 + 1] = svy[vi]
                anyVel = true
              }
            }
            if (anyVel) eng.posDirty = true
          }
        } else if (gpuIdle && canGpuIdle) {
          eng.clock += dt
          if (eng.idleMix < 1) {
            eng.idleMix += (1 - eng.idleMix) * (1 - Math.exp(-dt * 5.5))
            if (eng.idleMix > 0.998) eng.idleMix = 1
          }
          if (!idleVelClean) {
            var gv2 = eng.gVel, svx2 = eng.svx, svy2 = eng.svy, stillMoving = false
            for (var vj = 0; vj < NP; vj++) {
              if (Math.abs(svx2[vj]) > 1e-6 || Math.abs(svy2[vj]) > 1e-6) {
                svx2[vj] *= 0.65; svy2[vj] *= 0.65
                gv2[vj * 2] = svx2[vj]; gv2[vj * 2 + 1] = svy2[vj]
                stillMoving = true
              } else {
                svx2[vj] = 0; svy2[vj] = 0; gv2[vj * 2] = 0; gv2[vj * 2 + 1] = 0
              }
            }
            eng.posDirty = true
            if (!stillMoving) idleVelClean = true
          }
        } else {
          if (eng.idleMix > 0) {
            eng.idleMix *= Math.exp(-dt * 9)
            if (eng.idleMix < 0.002) eng.idleMix = 0
          }
          eng.step(dt)
          if (canGpuIdle && eng.clock - lastLiveInput > settleWait) {
            var maxD = Math.abs(eng.sm.skin - eng.target.skin)
            for (var ck = 0; ck < 5; ck++) maxD = Math.max(maxD, Math.abs(eng.sm.f[ck] - eng.target.f[ck]))
            if (maxD < 0.015) enterGpuIdle()
          }
        }
      }
      if (!stepCamAnim(dt)) stepCamera(dt)
      renderNow()
      raf = requestAnimationFrame(frame)
    }
    size()
    raf = requestAnimationFrame(frame)

    var onVV = function () { if (!running) renderNow() }
    var ro = null
    if (typeof window !== 'undefined') {
      window.addEventListener('resize', onVV)
      if (window.visualViewport) window.visualViewport.addEventListener('resize', onVV)
      if (typeof ResizeObserver !== 'undefined') {
        ro = new ResizeObserver(onVV)
        ro.observe(canvas)
      }
    }

    var cleanups = []
    if (options.interactive) {
      var dragging = false, dragPid = -1, dragX = 0, dragY = 0
      canvas.style.touchAction = 'none'
      updateCursor = function () { canvas.style.cursor = dragging ? 'grabbing' : (view.zoom > 1.01 ? 'grab' : 'zoom-in') }
      updateCursor()

      var onWheel = function (e) {
        e.preventDefault()
        stopCamAnim()
        var r = canvas.getBoundingClientRect()
        if (!r.width || !r.height) return
        var minR = Math.min(r.width, r.height)
        var ndcX = ((e.clientX - r.left) / r.width) * 2 - 1
        var ndcY = ((e.clientY - r.top) / r.height) * 2 - 1
        var wx = view.panX + ndcX * (r.width / (2 * RD * minR * view.zoom))
        var wy = view.panY + ndcY * (r.height / (2 * RD * minR * view.zoom))
        var sens = e.ctrlKey ? 0.012 : 0.0022
        var factor = Math.exp(-e.deltaY * sens)
        var nextZoom = cl(view.zoom * factor, MIN_ZOOM, MAX_ZOOM)
        view.zoom = nextZoom
        view.panX = wx - ndcX * (r.width / (2 * RD * minR * nextZoom))
        view.panY = wy - ndcY * (r.height / (2 * RD * minR * nextZoom))
        clampViewObj(view)
        if (!running || !smoothCam) { rView.zoom = view.zoom; rView.panX = view.panX; rView.panY = view.panY }
        updateCursor()
        notifyView()
        if (!running) renderNow()
      }
      var onDown = function (e) {
        if (e.button !== 0 || view.zoom <= 1.01) return
        stopCamAnim()
        dragging = true; dragPid = e.pointerId; dragX = e.clientX; dragY = e.clientY
        try { canvas.setPointerCapture(dragPid) } catch (_) {}
        updateCursor()
      }
      var onMove = function (e) {
        if (!dragging || e.pointerId !== dragPid) return
        var r = canvas.getBoundingClientRect()
        if (!r.width || !r.height) return
        var dx = e.clientX - dragX, dy = e.clientY - dragY
        dragX = e.clientX; dragY = e.clientY
        var pxPerUnit = Math.min(r.width, r.height) * RD * view.zoom
        view.panX -= dx / pxPerUnit
        view.panY -= dy / pxPerUnit
        clampViewObj(view)
        if (!running || !smoothCam) { rView.panX = view.panX; rView.panY = view.panY }
        notifyView()
        if (!running) renderNow()
      }
      var onUp = function (e) {
        if (!dragging || e.pointerId !== dragPid) return
        dragging = false
        try { canvas.releasePointerCapture(dragPid) } catch (_) {}
        dragPid = -1
        updateCursor()
      }
      var onDbl = function () {
        stopCamAnim()
        view.zoom = 1; view.panX = 0; view.panY = 0
        if (!running || !smoothCam) { rView.zoom = 1; rView.panX = 0; rView.panY = 0 }
        updateCursor(); notifyView()
        if (!running) renderNow()
      }
      canvas.addEventListener('wheel', onWheel, { passive: false })
      canvas.addEventListener('pointerdown', onDown)
      canvas.addEventListener('pointermove', onMove)
      canvas.addEventListener('pointerup', onUp)
      canvas.addEventListener('pointercancel', onUp)
      canvas.addEventListener('dblclick', onDbl)
      cleanups.push(function () {
        canvas.removeEventListener('wheel', onWheel)
        canvas.removeEventListener('pointerdown', onDown)
        canvas.removeEventListener('pointermove', onMove)
        canvas.removeEventListener('pointerup', onUp)
        canvas.removeEventListener('pointercancel', onUp)
        canvas.removeEventListener('dblclick', onDbl)
      })
    }

    return {
      set: function (values) {
        exitBakedToLive(false)
        readValues(values, eng.target)
        var d0 = Math.abs(eng.sm.skin - eng.target.skin)
        for (var sk = 0; sk < 5; sk++) d0 = Math.max(d0, Math.abs(eng.sm.f[sk] - eng.target.f[sk]))
        if (d0 < 0.002 && canGpuIdle) { enterGpuIdle(); return }
        wakeLiveCpu(d0)
      },
      get: function () {
        var o = { skin: eng.sm.skin }
        for (var k = 0; k < 5; k++) o[SLICES[k][0]] = eng.sm.f[k]
        return o
      },
      jump: function (values) {
        exitBakedToLive(false)
        readValues(values, eng.target)
        eng.sm.skin = eng.target.skin; eng.sm.f = eng.target.f.slice()
        eng.seed()
        if (canGpuIdle) { enterGpuIdle(); eng.idleMix = 1 }
        renderer.resetTrails()
        if (!running) renderNow()
      },
      bakePreset: function (opts) { return bakeResetMax(opts) },
      isPresetReady: function () { return !!bakedCache },
      playPreset: function (opts) {
        opts = opts || {}
        var run = function () {
          if (!bakedCache) return false
          gpuIdle = false
          bakedPlay.active = true
          bakedPlay.dir = (opts.dir === 'bwd' || opts.dir === 'rev') ? opts.dir : 'fwd'
          bakedPlay.speed = opts.speed > 0 ? +opts.speed : 1
          var hasWin = opts.clipDuration != null || opts.startSec != null || opts.endSec != null
          var clipDur = opts.clipDuration > 0 ? +opts.clipDuration : bakedCache.duration
          var sSec = opts.startSec != null ? cl(+opts.startSec, 0, Math.max(0, clipDur - 0.05)) : 0
          var eSec = opts.endSec != null ? cl(+opts.endSec, sSec + 0.05, clipDur) : clipDur
          bakedPlay.hasWindow = hasWin
          bakedPlay.clipDuration = clipDur
          bakedPlay.startSec = sSec
          bakedPlay.endSec = eSec
          bakedPlay.reachedEnd = false
          if (opts.elapsed != null) {
            bakedPlay.elapsed = cl(+opts.elapsed, 0, clipDur)
          } else if (opts.progress != null && !hasWin) {
            bakedPlay.elapsed = cl(+opts.progress, 0, 1) * clipDur
          } else {
            bakedPlay.elapsed = 0
          }
          var initP = bakedPlay.elapsed <= sSec ? 0 : bakedPlay.elapsed >= eSec ? 1 : cl((bakedPlay.elapsed - sSec) / Math.max(0.05, eSec - sSec), 0, 1)
          bakedPlay.progress = initP
          eng.idleMix = (canGpuIdle && bakedPlay.elapsed < sSec) ? 1 : 0
          bakedPlay.playing = true
          bakedPlay.onUpdate = typeof opts.onUpdate === 'function' ? opts.onUpdate : null
          bakedPlay.onDone = typeof opts.onDone === 'function' ? opts.onDone : null
          if (frozen) frozen = false
          applyBakedAt(bakedPlay.dir, initP, true)
          renderer.resetTrails()
          if (bakedPlay.onUpdate) bakedPlay.onUpdate(initP, true, bakedPlay.elapsed, clipDur)
          if (!running) renderNow()
          return true
        }
        if (bakedCache) return Promise.resolve(run())
        return bakeResetMax(opts).then(run)
      },
      scrubPreset: function (progress, dir) {
        if (!bakedCache) return
        gpuIdle = false
        eng.idleMix = 0
        bakedPlay.active = true
        if (dir === 'fwd' || dir === 'bwd' || dir === 'rev') bakedPlay.dir = dir
        bakedPlay.playing = false
        bakedPlay.progress = cl(+progress, 0, 1)
        applyBakedAt(bakedPlay.dir, bakedPlay.progress, true)
        renderer.resetTrails()
        if (!running) renderNow()
      },
      setPresetSpeed: function (speed) { if (speed > 0) bakedPlay.speed = +speed },
      stopPreset: function (returnToLive) {
        if (returnToLive) exitBakedToLive(true)
        else bakedPlay.playing = false
      },
      isGpuIdle: function () { return gpuIdle && !bakedPlay.active },
      getPresetState: function () {
        return {
          ready: !!bakedCache,
          active: bakedPlay.active,
          playing: bakedPlay.playing,
          dir: bakedPlay.dir,
          progress: bakedPlay.progress,
          speed: bakedPlay.speed,
          duration: bakedCache ? bakedCache.duration : 4.5,
          clipDuration: bakedPlay.clipDuration,
          startSec: bakedPlay.startSec,
          endSec: bakedPlay.endSec,
          elapsed: bakedPlay.elapsed,
        }
      },
      setTone: function (tone) { eng.theme = THEMES[tone] || THEMES.dark; renderer.resetTrails(); if (!running) renderNow() },
      setTransparentInside: function (on) { transparentInside = !!on; if (!running) renderNow() },
      setShape: function (shape) { eng.shape = shape === 'circle' ? 'circle' : 'square'; renderer.resetTrails(); if (!running) renderNow() },
      setDust: function (on) { eng.dust = !!on; renderer.resetTrails(); if (!running) renderNow() },
      setMacroMode: function (mode) {
        if (mode === 'auto' || mode === 'on' || mode === 'off') eng.macroMode = mode
        renderer.resetTrails(); notifyView()
        if (!running) renderNow()
      },
      getMacroMode: function () { return eng.macroMode },
      setMacro: function (params) {
        if (!params) return
        for (var k in eng.macro) if (params[k] != null) eng.macro[k] = clamp01(params[k])
        if (!running) renderNow()
      },
      getMacro: function () {
        var copy = {}
        for (var k in eng.macro) copy[k] = eng.macro[k]
        copy.mode = eng.macroMode
        copy.mix = eng.computeMacroMix(rView.zoom)
        return copy
      },
      setView: function (next) {
        if (!next) return
        stopCamAnim()
        if (next.zoom != null) view.zoom = +next.zoom
        if (next.panX != null) view.panX = +next.panX
        if (next.panY != null) view.panY = +next.panY
        clampViewObj(view)
        if (next.immediate || !running || !smoothCam) {
          rView.zoom = view.zoom; rView.panX = view.panX; rView.panY = view.panY
        }
        notifyView()
        if (!running) renderNow()
      },
      animateView: function (opts) {
        opts = opts || {}
        var from = {
          zoom: opts.from && opts.from.zoom != null ? +opts.from.zoom : rView.zoom,
          panX: opts.from && opts.from.panX != null ? +opts.from.panX : rView.panX,
          panY: opts.from && opts.from.panY != null ? +opts.from.panY : rView.panY,
        }
        var to = {
          zoom: opts.to && opts.to.zoom != null ? +opts.to.zoom : rView.zoom,
          panX: opts.to && opts.to.panX != null ? +opts.to.panX : rView.panX,
          panY: opts.to && opts.to.panY != null ? +opts.to.panY : rView.panY,
        }
        clampViewObj(from); clampViewObj(to)
        view.zoom = rView.zoom = from.zoom
        view.panX = rView.panX = from.panX
        view.panY = rView.panY = from.panY
        camAnim = {
          from: from,
          to: to,
          duration: opts.duration > 0 ? +opts.duration : 4.0,
          elapsed: 0,
          easing: opts.easing || 'easeInOut',
          onProgress: typeof opts.onProgress === 'function' ? opts.onProgress : null,
          onDone: typeof opts.onDone === 'function' ? opts.onDone : null,
        }
        notifyView()
        return { stop: stopCamAnim }
      },
      stopViewAnimation: stopCamAnim,
      isViewAnimating: function () { return !!camAnim },
      getView: function () {
        return { zoom: rView.zoom, panX: rView.panX, panY: rView.panY, targetZoom: view.zoom, macroMix: eng.computeMacroMix(rView.zoom) }
      },
      resetView: function (immediate) {
        stopCamAnim()
        view.zoom = 1; view.panX = 0; view.panY = 0
        if (immediate || !running || !smoothCam) { rView.zoom = 1; rView.panX = 0; rView.panY = 0 }
        notifyView()
        if (!running) renderNow()
      },
      getRenderer: function () { return renderer.kind },
      toPNG: function (opts) {
        opts = typeof opts === 'number' ? { size: opts } : (opts || {})
        var baseS = opts.size > 0 ? +opts.size : Math.max(2048, Math.max(W, H))
        var exportView = opts.cropToView ? rView : { zoom: 1, panX: 0, panY: 0 }
        var ew = baseS, eh = baseS
        if (opts.cropToView && W > 0 && H > 0) {
          if (W >= H) { ew = baseS; eh = Math.max(64, Math.round((baseS * H) / W)) }
          else { eh = baseS; ew = Math.max(64, Math.round((baseS * W) / H)) }
        }
        var trans = opts.transparentInside != null ? !!opts.transparentInside : transparentInside
        return renderer.exportImage(ew, eh, trans, exportView, 'image/png')
      },
      toJPG: function (opts) {
        opts = typeof opts === 'number' ? { size: opts } : (opts || {})
        var baseS = opts.size > 0 ? +opts.size : Math.max(2048, Math.max(W, H))
        var exportView = opts.cropToView ? rView : { zoom: 1, panX: 0, panY: 0 }
        var ew = baseS, eh = baseS
        if (opts.cropToView && W > 0 && H > 0) {
          if (W >= H) { ew = baseS; eh = Math.max(64, Math.round((baseS * H) / W)) }
          else { eh = baseS; ew = Math.max(64, Math.round((baseS * W) / H)) }
        }
        return renderer.exportImage(ew, eh, false, exportView, 'image/jpeg', opts.quality != null ? opts.quality : 0.95, opts.bg)
      },
      toSVG: function (opts) {
        opts = opts || {}
        return eng.toSVG({
          size: opts.size,
          dust: opts.dust,
          shape: opts.shape,
          precision: opts.precision,
          inline: opts.inline,
          clipId: opts.clipId,
          cropToView: !!opts.cropToView,
          view: rView,
          transparentInside: opts.transparentInside != null ? !!opts.transparentInside : transparentInside,
        })
      },
      toSVGBlob: function (opts) {
        return new Blob([this.toSVG(opts)], { type: 'image/svg+xml;charset=utf-8' })
      },
      startRecording: function (opts) {
        opts = opts || {}
        if (activeRec) return activeRec
        if (typeof canvas.captureStream !== 'function' || typeof MediaRecorder === 'undefined') {
          throw new Error('Video recording is not supported in this browser')
        }
        var picked = pickRecorderMime()
        var fps = opts.fps > 0 ? +opts.fps : 60
        var bitrate = opts.bitrate > 0 ? +opts.bitrate : 28000000
        var stream = canvas.captureStream(fps)
        var recOpts = { videoBitsPerSecond: bitrate }
        if (picked && picked.mime) recOpts.mimeType = picked.mime
        var mr = new MediaRecorder(stream, recOpts)
        var chunks = [], t0 = performance.now()
        mr.ondataavailable = function (e) { if (e.data && e.data.size > 0) chunks.push(e.data) }
        var handle = {
          mime: mr.mimeType || (picked && picked.mime) || 'video/webm',
          ext: (mr.mimeType && mr.mimeType.indexOf('mp4') >= 0) ? 'mp4' : ((picked && picked.ext) || 'webm'),
          isRecording: function () { return mr.state === 'recording' },
          stop: function () {
            return new Promise(function (resolve) {
              var finish = function () {
                activeRec = null
                try { stream.getTracks().forEach(function (tr) { tr.stop() }) } catch (_) {}
                var mime = mr.mimeType || handle.mime
                var blob = new Blob(chunks, { type: mime })
                if (!running) renderNow()
                resolve({ blob: blob, ext: handle.ext, mime: mime, durationMs: Math.round(performance.now() - t0) })
              }
              if (mr.state === 'inactive') return finish()
              mr.onstop = finish
              mr.stop()
            })
          },
        }
        activeRec = handle
        renderNow() // force opaque bg on frame 0 before MediaRecorder captures
        mr.start(250)
        return handle
      },
      setFrozen: function (on) {
        var next = !!on
        if (next === frozen) return
        frozen = next
        if (frozen) {
          eng.svx.fill(0); eng.svy.fill(0); eng.gVel.fill(0)
          eng.posDirty = true
          renderer.resetTrails()
        }
        if (!running) renderNow()
      },
      isFrozen: function () { return frozen },
      pause: function () { running = false; cancelAnimationFrame(raf) },
      resume: function () { if (!running && !destroyed) { running = true; last = 0; raf = requestAnimationFrame(frame) } },
      destroy: function () {
        destroyed = true; running = false; cancelAnimationFrame(raf)
        if (activeRec) { try { activeRec.stop() } catch (_) {} activeRec = null }
        if (ro) { try { ro.disconnect() } catch (_) {} ro = null }
        if (typeof window !== 'undefined') {
          window.removeEventListener('resize', onVV)
          if (window.visualViewport) window.visualViewport.removeEventListener('resize', onVV)
        }
        for (var i = 0; i < cleanups.length; i++) cleanups[i]()
        renderer.destroy()
      },
    }
  }

  function fromSensors(skinDelta, faceRise) {
    var out = {}
    if (skinDelta != null) out.skin = nz(skinDelta, TUNE.P_DEAD, TUNE.P_FULL)
    if (faceRise) for (var k = 0; k < 5; k++) {
      var names = SLICES[k]
      for (var j = 0; j < names.length; j++) if (faceRise[names[j]] != null) out[names[0]] = nz(faceRise[names[j]], TUNE.V_DEAD, TUNE.V_FULL)
    }
    return out
  }

  function second(a) { var s = a.slice().sort(function (x, y) { return y - x }); return s.length > 1 ? s[1] : (s[0] || 0) }

  function fromState(state, options) {
    var out = {}
    if (!state || !state.emos) return out
    var mode = (options && options.skin) || 'auto'
    var Ps = []
    for (var i = 0; i < state.emos.length; i++) {
      var em = state.emos[i], k = idx(em.emo)
      if (k < 0) continue
      var waiting = em.state === 'wait'
      out[SLICES[k][0]] = waiting ? 0 : clamp01(em.V || 0)
      if (!waiting) Ps.push(clamp01(em.P || 0))
    }
    var live = mode === 'live' || (mode === 'auto' && state.mode === 'running')
    if (live) {
      var cur = state.emos[state.idx]
      if (state.contact && state.gsr_us != null && cur && cur.g_base) out.skin = nz(state.gsr_us / cur.g_base - 1, TUNE.P_DEAD, TUNE.P_FULL)
    } else if (state.mode === 'idle') {
      out.skin = 0
    } else {
      out.skin = second(Ps)
    }
    return out
  }
  function idx(name) {
    for (var k = 0; k < 5; k++) if (SLICES[k].indexOf(name) >= 0) return k
    return -1
  }

  var FACE_ON = { despair: 0.78, panic: 0.88, euphoria: 0.76, rage: 0.88, revulsion: 0.55 }
  var FACE_OFF = { despair: 0.06, panic: 0.08, euphoria: 0.05, rage: 0.07, revulsion: 0.06 }
  var FACE_OFF1 = { despair: 0, panic: 0, euphoria: 0, rage: 0, revulsion: 0, skin: 0 }
  var FACE_MAX = { despair: 1, panic: 1, euphoria: 1, rage: 1, revulsion: 1, skin: 1 }
  var mix = function (f, s) { var o = { skin: s }; for (var k in f) o[k] = f[k]; return o }
  var PROFILES = { absolute: mix(FACE_OFF, 0.08), disguised: mix(FACE_OFF, 0.86), dramatic: mix(FACE_ON, 0.08), exposed: mix(FACE_ON, 0.86), reset: mix(FACE_OFF1, 0.08), max: mix(FACE_MAX, 1) }
  var PROFILE_NAMES = { 1: 'absolute', 2: 'disguised', 3: 'dramatic', 4: 'exposed', 5: 'reset', 6: 'max' }

  root.AbstandSand = { mount: mount, fromState: fromState, fromSensors: fromSensors, PROFILE_NAMES: PROFILE_NAMES, TUNE: TUNE, PROFILES: PROFILES, DEFAULT_MACRO: DEFAULT_MACRO, SLICES: SLICES.map(function (s) { return s[0] }) }
})(typeof window !== 'undefined' ? window : this)
