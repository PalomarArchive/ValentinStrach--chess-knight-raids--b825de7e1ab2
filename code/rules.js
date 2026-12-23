  // ---- Moteur : cases 0 (a1) à 63 (h8) ; pièces 1 à 6 = P C F T D R, positives pour les Blancs, négatives pour les Noirs.
  var DN = [[1, 2], [2, 1], [2, -1], [1, -2], [-1, -2], [-2, -1], [-2, 1], [-1, 2]], DB = [[1, 1], [1, -1], [-1, 1], [-1, -1]], DR = [[1, 0], [-1, 0], [0, 1], [0, -1]], DQ = DB.concat(DR);
  function pas(q, d) { // case atteinte, ou -1 hors de l'échiquier
    var f = (q % 8) + d[0], r = (q >> 3) + d[1];
    if (0 > f) return -1; if (f > 7) return -1; if (0 > r) return -1; if (r > 7) return -1;
    return r * 8 + f;
  }
  var SAUT = {}, RAYON = {};
  (function () {
    var q, i;
    SAUT.n = []; SAUT.k = []; RAYON.b = []; RAYON.r = [];
    function rayons(l) { return l.map(function (d) { var o = [], x = pas(q, d); while (x >= 0) { o.push(x); x = pas(x, d); } return o; }).filter(function (o) { return o.length > 0; }); }
    function sauts(l) { return l.map(function (d) { return pas(q, d); }).filter(function (x) { return x >= 0; }); }
    for (i = 0; 64 > i; i += 1) { q = i; SAUT.n.push(sauts(DN)); SAUT.k.push(sauts(DQ)); RAYON.b.push(rayons(DB)); RAYON.r.push(rayons(DR)); }
  })();
  function depart() {
    var b = new Int8Array(64), t = [4, 2, 3, 5, 6, 3, 2, 4], i;
    for (i = 0; 8 > i; i += 1) { b[i] = t[i]; b[8 + i] = 1; b[48 + i] = -1; b[56 + i] = -t[i]; }
    return { b: b, t: 1, c: 15, e: -1 };
  }
  function glisse(b, l, v, p) { // première pièce rencontrée sur un rayon : v ou p ?
    var i, j, r, x;
    for (i = 0; l.length > i; i += 1) {
      r = l[i];
      for (j = 0; r.length > j; j += 1) { x = b[r[j]]; if (x !== 0) { if (x === v) return true; if (x === p) return true; break; } }
    }
    return false;
  }
  function attaque(b, q, t) { // la case q est-elle attaquée par le camp t ?
    var i, l = SAUT.n[q], f = q % 8, r = (q >> 3) - t;
    for (i = 0; l.length > i; i += 1) if (b[l[i]] === 2 * t) return true;
    l = SAUT.k[q];
    for (i = 0; l.length > i; i += 1) if (b[l[i]] === 6 * t) return true;
    if (r >= 0) if (8 > r) { if (f > 0) if (b[r * 8 + f - 1] === t) return true; if (7 > f) if (b[r * 8 + f + 1] === t) return true; }
    return glisse(b, RAYON.b[q], 3 * t, 5 * t) || glisse(b, RAYON.r[q], 4 * t, 5 * t);
  }
  function echec(b, t) { var q = b.indexOf(6 * t); return attaque(b, q, -t); }
  function coup(a, z, p) { return a + 64 * z + 4096 * (p || 0); }
  function poser(b, m, e) { // déplace les pièces sur b, sur place
    var a = m % 64, z = (m >> 6) % 64, p = m >> 12, x = b[a], t = x > 0 ? 1 : -1, k = x * t;
    if (k === 1) if (z === e) b[z - 8 * t] = 0;
    if (k === 6) if (Math.abs(z - a) === 2) { if (z > a) { b[a + 1] = b[a + 3]; b[a + 3] = 0; } else { b[a - 1] = b[a - 4]; b[a - 4] = 0; } }
    b[z] = p ? p * t : x; b[a] = 0;
  }
  var PERD = {}; PERD[0] = 2; PERD[7] = 1; PERD[4] = 3; PERD[56] = 8; PERD[63] = 4; PERD[60] = 12;
  function jouer(s, m) {
    var b = s.b.slice(), a = m % 64, z = (m >> 6) % 64, k = Math.abs(b[a]), e = -1;
    poser(b, m, s.e);
    if (k === 1) if (Math.abs(z - a) === 16) e = (a + z) / 2;
    return { b: b, t: -s.t, c: s.c ? s.c & ~((PERD[a] || 0) | (PERD[z] || 0)) : 0, e: e };
  }
  var tampon = new Int8Array(64);
  function sur(s, m) { tampon.set(s.b); poser(tampon, m, s.e); return !echec(tampon, s.t); }
  function roque(s, a, z) {
    var t = s.t, b = s.b, h = t === 1 ? 4 : 60, d = z > a, bit = (d ? 1 : 2) * (t === 1 ? 1 : 4), v = d ? [1, 2] : [-1, -2, -3], i;
    if (a !== h) return false; if (!(s.c & bit)) return false; if (b[d ? h + 3 : h - 4] !== 4 * t) return false;
    for (i = 0; v.length > i; i += 1) if (b[h + v[i]] !== 0) return false;
    return !(attaque(b, h, -t) || attaque(b, h + (d ? 1 : -1), -t));
  }
  // Coups possibles sans regarder la sécurité du roi.
  function bruts(s) {
    var b = s.b, t = s.t, o = [], a, x;
    function va(z, pr) { if (pr) if (z > 55 || 8 > z) { [5, 4, 3, 2].forEach(function (p) { o.push(coup(a, z, p)); }); return; } o.push(coup(a, z)); }
    function vise(z) { var y = b[z] * t; if (0 >= y) if (y !== -6) va(z); }
    function rayon(r) { var j; for (j = 0; r.length > j; j += 1) { vise(r[j]); if (b[r[j]] !== 0) break; } }
    for (a = 0; 64 > a; a += 1) {
      x = b[a] * t;
      if (x === 1) {
        if (b[a + 8 * t] === 0) { va(a + 8 * t, 1); if ((a >> 3) === (t === 1 ? 1 : 6)) if (b[a + 16 * t] === 0) va(a + 16 * t, 1); }
        [-1, 1].forEach(function (d) { var z = pas(a, [d, t]); if (z >= 0) { if (z === s.e) { va(z, 1); return; } if (0 > b[z] * t) if (b[z] * t !== -6) va(z, 1); } });
      }
      if (x === 2) SAUT.n[a].forEach(vise);
      if (x === 3 || x === 5) RAYON.b[a].forEach(rayon);
      if (x === 4 || x === 5) RAYON.r[a].forEach(rayon);
      if (x === 6) { SAUT.k[a].forEach(vise); if (roque(s, a, a + 2)) va(a + 2); if (roque(s, a, a - 2)) va(a - 2); }
    }
    return o;
  }
  function coups(s) { return bruts(s).filter(function (m) { return sur(s, m); }); }
  function geste(b, a, z) { // la pièce de a peut-elle glisser ou sauter en z ? (hors pions et roque)
    var k = Math.abs(b[a]), i, j, l = [];
    if (k === 2) return SAUT.n[a].indexOf(z) >= 0;
    if (k === 6) return SAUT.k[a].indexOf(z) >= 0;
    if (k !== 4) l = l.concat(RAYON.b[a]); if (k !== 3) l = l.concat(RAYON.r[a]);
    for (i = 0; l.length > i; i += 1) if (l[i].indexOf(z) >= 0) { for (j = 0; l[i][j] !== z; j += 1) if (b[l[i][j]] !== 0) return false; return true; }
    return false;
  }
  function legal(s, m) {
    var b = s.b, t = s.t, a = m % 64, z = (m >> 6) % 64, x = b[a] * t, y = b[z] * t, d = z - a;
    if (0 >= x) return false; if (y > 0) return false; if (y === -6) return false;
    if (x === 1) {
      if (d === 8 * t) { if (y !== 0) return false; }
      else if (d === 16 * t) { if ((a >> 3) !== (t === 1 ? 1 : 6)) return false; if (y !== 0) return false; if (b[a + 8 * t] !== 0) return false; }
      else { if (pas(a, [-1, t]) !== z) if (pas(a, [1, t]) !== z) return false; if (y === 0) if (z !== s.e) return false; }
      if ((z > 55 || 8 > z) !== (m > 4095)) return false;
    } else if (x === 6) { if (SAUT.k[a].indexOf(z) === -1) if (!(Math.abs(d) === 2)) return false; else if (!roque(s, a, z)) return false; }
    else if (!geste(b, a, z)) return false;
    return sur(s, m);
  }
  var COLS = 'abcdefgh';
  function nomCase(q) { return COLS.charAt(q % 8) + ((q >> 3) + 1); }
  function lire(u) { return coup(COLS.indexOf(u.charAt(0)) + 8 * (u.charAt(1) - 1), COLS.indexOf(u.charAt(2)) + 8 * (u.charAt(3) - 1)); }
