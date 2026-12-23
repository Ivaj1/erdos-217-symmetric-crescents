// Independent checker for centrally symmetric crescent configurations (Erdos problem 217).
// Written from the statement in PROOF.md sections 4.1 and 4.4 only (not from sym12.rs).
//
// X = {+-p_0, ..., +-p_{m-1}}, |p_0| < ... < |p_{m-1}|.  Colours: S_k (k < m) = value |2p_k|^2,
// and "other" colours with ids m, m+1, ... (numbered by first appearance).  A pattern on v vectors
// lists, for every pair i<j<v in the order (0,1),(0,2),(1,2),(0,3),..., the colours of
// D+ = |p_i+p_j|^2 and D- = |p_i-p_j|^2.
//
// Exclusion (all exact, i128 with checked arithmetic; overflow or limits => pattern KEPT):
// colour values x lie in the solution space L of 2D+ + 2D- = s_i + s_j; a realisation is a point
// of the open cone spanned by an integer basis of L in which every free colour is positive.
// That cone is cut into open simplicial cones (plus lower-dimensional walls); a piece is excluded if
//   - a linear form that must be > 0 is <= 0 at all generators,
//   - a difference of two colours is 0 at all generators,
//   - a quadratic form that must be > 0 has all monomial coefficients <= 0 (piece coordinates),
//   - a 3x3 minor of the Gram matrix M (rank 2) has all coefficients of one sign, not all 0.
// usage: xcheck m threads [node_limit] [noMult]
use std::collections::HashSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

type E = [u8; 2];

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

// pair list in storage order
fn pairs(v: usize) -> Vec<(usize, usize)> {
    let mut p = vec![];
    for j in 1..v {
        for i in 0..j {
            p.push((i, j));
        }
    }
    p
}

// canonical form: minimum over sign flips (p_0 fixed) of the first-appearance relabelled sequence
fn canon(e: &[E], v: usize, m: u8) -> Vec<E> {
    let pr = pairs(v);
    let mut best: Vec<E> = vec![];
    for mask in 0..(1u32 << (v - 1)) {
        let sg = |i: usize| if i == 0 { 0 } else { (mask >> (i - 1)) & 1 };
        let mut map = [255u8; 64];
        let mut next = m;
        let mut q: Vec<E> = Vec::with_capacity(e.len());
        for (k, &(i, j)) in pr.iter().enumerate() {
            let mut x = e[k];
            if sg(i) != sg(j) {
                x.swap(0, 1);
            }
            for t in 0..2 {
                if x[t] >= m {
                    let id = (x[t] - m) as usize;
                    if map[id] == 255 {
                        map[id] = next;
                        next += 1;
                    }
                    x[t] = map[id];
                }
            }
            q.push(x);
        }
        if best.is_empty() || q < best {
            best = q;
        }
    }
    best
}

// ---------------- combinatorial conditions ----------------
struct Comb {
    m: usize,
    use_mult: bool,
}
impl Comb {
    // e: entries for the first e.len() pairs of a pattern on v vectors (partial allowed)
    fn ok(&self, e: &[E], v: usize) -> bool {
        let m = self.m;
        let pr = pairs(v);
        // (4): for every point p_i and every colour, at most 3 points at that distance; orthogonality
        let mut cnt = vec![[0u8; 64]; v];
        let mut orth = vec![0u8; v];
        for i in 0..v {
            cnt[i][i] += 1; // -p_i at distance s_i
        }
        let mut nons: Vec<u8> = vec![];
        let mut a = vec![0usize; m];
        let mut b = [0usize; 64];
        for (k, x) in e.iter().enumerate() {
            let (i, j) = pr[k];
            for t in 0..2 {
                let c = x[t] as usize;
                cnt[i][c] += 1;
                cnt[j][c] += 1;
                if c < m {
                    if c >= j {
                        return false; // (2)
                    }
                    a[c] += 1;
                } else {
                    b[c - m] += 1;
                    if !nons.contains(&x[t]) {
                        nons.push(x[t]);
                    }
                }
            }
            if x[0] == x[1] {
                orth[i] += 1;
                orth[j] += 1;
            }
        }
        for i in 0..v {
            if orth[i] > 1 {
                return false;
            }
            for c in 0..64 {
                if cnt[i][c] > 3 {
                    return false;
                }
            }
        }
        if nons.len() > m - 1 {
            return false;
        }
        if self.use_mult {
            let mut av: Vec<usize> = a.clone();
            av.sort_unstable_by(|x, y| y.cmp(x));
            for (r, &x) in av.iter().enumerate() {
                if x + r > m - 1 {
                    return false;
                }
            }
            let mut bv: Vec<usize> = b.iter().cloned().filter(|&x| x > 0).collect();
            bv.sort_unstable_by(|x, y| y.cmp(x));
            for (r, &x) in bv.iter().enumerate() {
                if x + r > m - 1 {
                    return false;
                }
            }
        }
        true
    }
}

// ---------------- algebra ----------------
struct Forms {
    nc: usize,
    pos: Vec<Vec<i64>>,          // linear forms that must be > 0
    nz: Vec<(usize, usize)>,     // colours that must differ
    quad: Vec<Vec<i64>>,         // (unused in this version)
    lf: Vec<Vec<i64>>,           // linear forms used by qterms
    qterms: Vec<Vec<(i64, usize, usize)>>, // quadratic forms sum c*lf[a]*lf[b], must be > 0
    mlin: Vec<Vec<Vec<i64>>>,    // M[i][j] as linear form (nv x nv), empty vec if unknown
    minors: Vec<([usize; 3], [usize; 3])>,
    basis: Vec<Vec<i128>>,       // root generators
}

fn lin_unit(nc: usize, c: usize) -> Vec<i64> {
    let mut f = vec![0i64; nc];
    f[c] = 1;
    f
}
fn lin_comb(a: &[i64], ca: i64, b: &[i64], cb: i64) -> Vec<i64> {
    a.iter().zip(b).map(|(x, y)| ca * x + cb * y).collect()
}
fn quad_prod(nc: usize, q: &mut Vec<i64>, l1: &[i64], l2: &[i64], s: i64) {
    for a in 0..nc {
        for b in 0..nc {
            q[a * nc + b] += s * (l1[a] * l2[b] + l1[b] * l2[a]);
        }
    }
}

// returns None if the linear system has only the zero solution
fn build(v: usize, e: &[E], m: usize, nonlinear: bool) -> Option<Forms> {
    let pr = pairs(v);
    // compact colour ids
    let mut ids: Vec<u8> = (0..v as u8).collect();
    for x in e {
        for t in 0..2 {
            if x[t] as usize >= m && !ids.contains(&x[t]) {
                ids.push(x[t]);
            }
        }
    }
    let nc = ids.len();
    let ci = |c: u8| ids.iter().position(|&z| z == c).unwrap();
    // linear system
    let mut rows: Vec<Vec<i128>> = vec![];
    let mut ent: Vec<(usize, usize, usize, usize)> = vec![];
    for (k, x) in e.iter().enumerate() {
        let (i, j) = pr[k];
        let (p, q) = (ci(x[0]), ci(x[1]));
        let mut r = vec![0i128; nc];
        r[p] += 2;
        r[q] += 2;
        r[i] -= 1;
        r[j] -= 1;
        rows.push(r);
        ent.push((i, j, p, q));
    }
    let basis = nullspace(rows, nc);
    if basis.is_empty() {
        return None;
    }
    let mut pos = vec![];
    for c in 0..nc {
        pos.push(lin_unit(nc, c));
    }
    for k in 0..v - 1 {
        pos.push(lin_comb(&lin_unit(nc, k + 1), 1, &lin_unit(nc, k), -1));
    }
    let mut mlin: Vec<Vec<Vec<i64>>> = vec![vec![vec![]; v]; v];
    for i in 0..v {
        mlin[i][i] = lin_unit(nc, i);
    }
    for &(i, j, p, q) in &ent {
        for c in [p, q] {
            if c != j {
                pos.push(lin_comb(&lin_unit(nc, j), 1, &lin_unit(nc, c), -1));
            } else {
                pos.push(vec![0; nc]); // D = s_j is impossible: form 0 excludes
            }
        }
        let mm = lin_comb(&lin_unit(nc, p), 1, &lin_unit(nc, q), -1);
        for sgn in [1i64, -1] {
            let a = lin_comb(&lin_unit(nc, i), 4, &lin_unit(nc, j), 1);
            pos.push(lin_comb(&a, 1, &mm, 4 * sgn));
            let b = lin_comb(&lin_unit(nc, i), 1, &lin_unit(nc, j), 4);
            pos.push(lin_comb(&b, 1, &mm, 4 * sgn));
        }
        mlin[i][j] = mm.clone();
        mlin[j][i] = mm;
    }
    let mut nz = vec![];
    for a in 0..nc {
        for b in a + 1..nc {
            nz.push((a, b));
        }
    }
    let mut quad = vec![];
    let mut minors = vec![];
    let mut lf: Vec<Vec<i64>> = (0..nc).map(|c| lin_unit(nc, c)).collect();
    let mut qterms: Vec<Vec<(i64, usize, usize)>> = vec![];
    if nonlinear {
        for &(i, j, _, _) in &ent {
            lf.push(mlin[i][j].clone());
            let t = lf.len() - 1;
            qterms.push(vec![(1, i, j), (-1, t, t)]); // M_ii M_jj - M_ij^2 (M_ii = colour i)
        }
        for &(i, j, _, _) in ent.iter().take(0) {
            let mut q = vec![0i64; nc * nc];
            quad_prod(nc, &mut q, &mlin[i][i], &mlin[j][j], 1);
            let mij = mlin[i][j].clone();
            quad_prod(nc, &mut q, &mij, &mij, -1);
            quad.push(q);
        }
        // Heron for all triangles of known sides, modulo the half-turn
        let npts = 2 * v;
        let dist = |a: usize, b: usize| -> Option<usize> {
            let (i, si, j, sj) = (a / 2, a % 2, b / 2, b % 2);
            if i == j {
                return Some(i);
            }
            let (i, j) = if i < j { (i, j) } else { (j, i) };
            let k = j * (j - 1) / 2 + i;
            if k >= e.len() {
                return None;
            }
            Some(if si == sj { ci(e[k][1]) } else { ci(e[k][0]) })
        };
        let neg = |a: usize| a ^ 1;
        for a in 0..npts {
            for b in a + 1..npts {
                for c in b + 1..npts {
                    let mut t = [neg(a), neg(b), neg(c)];
                    t.sort();
                    if t < [a, b, c] {
                        continue;
                    }
                    let (x, y, z) = match (dist(a, b), dist(a, c), dist(b, c)) {
                        (Some(x), Some(y), Some(z)) => (x, y, z),
                        _ => continue,
                    };
                    // 2(xy+yz+zx) - x^2 - y^2 - z^2
                    qterms.push(vec![(2, x, y), (2, y, z), (2, x, z), (-1, x, x), (-1, y, y), (-1, z, z)]);
                }
            }
        }
        // minors: all 3x3 minors (R <= C) whose entries are known
        let known = |i: usize, j: usize| !mlin[i][j].is_empty();
        let mut trip = vec![];
        for a in 0..v {
            for b in a + 1..v {
                for c in b + 1..v {
                    trip.push([a, b, c]);
                }
            }
        }
        for x in 0..trip.len() {
            for y in x..trip.len() {
                let (r, c) = (trip[x], trip[y]);
                if r.iter().all(|&i| c.iter().all(|&j| known(i, j))) {
                    minors.push((r, c));
                }
            }
        }
    }
    Some(Forms { nc, pos, nz, quad, lf, qterms, mlin, minors, basis })
}

// fraction-free elimination; basis of the solution space, free colour > 0, other free colours 0
fn nullspace(mut a: Vec<Vec<i128>>, nc: usize) -> Vec<Vec<i128>> {
    let mut piv: Vec<usize> = vec![];
    let mut r = 0;
    for col in 0..nc {
        let k = match (r..a.len()).find(|&k| a[k][col] != 0) {
            Some(k) => k,
            None => continue,
        };
        a.swap(r, k);
        if a[r][col] < 0 {
            for x in a[r].iter_mut() {
                *x = -*x;
            }
        }
        let pr = a[r].clone();
        for i in 0..a.len() {
            if i != r && a[i][col] != 0 {
                let f = a[i][col];
                for t in 0..nc {
                    a[i][t] = a[i][t] * pr[col] - pr[t] * f;
                }
                let g = a[i].iter().fold(0, |g, &x| gcd(g, x));
                if g > 1 {
                    for x in a[i].iter_mut() {
                        *x /= g;
                    }
                }
            }
        }
        piv.push(col);
        r += 1;
    }
    let mut out = vec![];
    let mut dl: i128 = 1;
    for (ri, &pc) in piv.iter().enumerate() {
        let d = a[ri][pc];
        dl = dl / gcd(dl, d) * d;
    }
    for f in 0..nc {
        if piv.contains(&f) {
            continue;
        }
        let mut w = vec![0i128; nc];
        w[f] = dl;
        for (ri, &pc) in piv.iter().enumerate() {
            w[pc] = -a[ri][f] * (dl / a[ri][pc]);
        }
        let g = w.iter().fold(0, |g, &x| gcd(g, x));
        for x in w.iter_mut() {
            *x /= g;
        }
        out.push(w);
    }
    // sanity: every basis vector solves the system
    out
}

fn dot(f: &[i64], w: &[i128]) -> Option<i128> {
    let mut s: i128 = 0;
    for (a, b) in f.iter().zip(w) {
        s = s.checked_add((*a as i128).checked_mul(*b)?)?;
    }
    Some(s)
}

#[derive(PartialEq, Debug, Clone, Copy)]
enum V {
    Excluded,
    Kept,
}

struct Stat {
    nodes: usize,
    overflow: bool,
    limit: bool,
}

fn split_at(g: &Vec<Vec<i128>>, a: usize, b: usize, w: Vec<i128>, st: &mut Vec<(Vec<Vec<i128>>, usize)>, walls: bool, d: usize) {
    let gg = w.iter().fold(0, |x, &y| gcd(x, y));
    let w: Vec<i128> = w.iter().map(|x| x / gg).collect();
    let mut p1 = g.clone();
    p1[a] = w.clone();
    let mut p2 = g.clone();
    p2[b] = w.clone();
    let mut p3: Vec<Vec<i128>> = g.iter().enumerate().filter(|(i, _)| *i != a && *i != b).map(|(_, x)| x.clone()).collect();
    p3.push(w);
    st.push((p1, d + 1));
    st.push((p2, d + 1));
    if walls {
        st.push((p3, d + 1));
    }
}

fn decide(fm: &Forms, nonlinear: bool, limit: usize, stat: &mut Stat) -> V {
    let nc = fm.nc;
    // two colours equal on the whole solution space
    for &(p, q) in &fm.nz {
        if fm.basis.iter().all(|w| w[p] == w[q]) {
            return V::Excluded;
        }
    }
    let mut st: Vec<(Vec<Vec<i128>>, usize)> = vec![(fm.basis.clone(), 0)];
    while let Some((g, depth)) = st.pop() {
        stat.nodes += 1;
        if stat.nodes > limit {
            stat.limit = true;
            return V::Kept;
        }
        let k = g.len();
        // linear forms that must be positive
        let mut cand: Option<(usize, usize, Vec<i128>)> = None;
        let mut excluded = false;
        for f in &fm.pos {
            let mut vals = Vec::with_capacity(k);
            for w in &g {
                match dot(f, w) {
                    Some(x) => vals.push(x),
                    None => {
                        stat.overflow = true;
                        return V::Kept;
                    }
                }
            }
            if vals.iter().all(|&x| x <= 0) {
                excluded = true;
                break;
            }
            if cand.is_none() {
                if let (Some(a), Some(b)) = (vals.iter().position(|&x| x > 0), vals.iter().position(|&x| x < 0)) {
                    // W = f(a) w_b - f(b) w_a, f(W) = 0
                    let mut w = vec![0i128; nc];
                    for t in 0..nc {
                        match vals[a].checked_mul(g[b][t]).and_then(|x| vals[b].checked_mul(g[a][t]).and_then(|y| x.checked_sub(y))) {
                            Some(z) => w[t] = z,
                            None => {
                                stat.overflow = true;
                                return V::Kept;
                            }
                        }
                    }
                    cand = Some((a, b, w));
                }
            }
        }
        if excluded {
            continue;
        }
        if let Some((a, b, w)) = cand {
            split_at(&g, a, b, w, &mut st, nonlinear, depth);
            continue;
        }
        if !nonlinear {
            return V::Kept; // full-dimensional open piece on which all linear conditions hold
        }
        // differences of colours
        let mut ndc: Option<(usize, usize, Vec<i128>)> = None;
        for &(p, q) in &fm.nz {
            let vals: Vec<i128> = g.iter().map(|w| w[p] - w[q]).collect();
            if vals.iter().all(|&x| x == 0) {
                excluded = true;
                break;
            }
            if ndc.is_none() {
                if let (Some(a), Some(b)) = (vals.iter().position(|&x| x > 0), vals.iter().position(|&x| x < 0)) {
                    let mut w = vec![0i128; nc];
                    for t in 0..nc {
                        match vals[a].checked_mul(g[b][t]).and_then(|x| vals[b].checked_mul(g[a][t]).and_then(|y| x.checked_sub(y))) {
                            Some(z) => w[t] = z,
                            None => {
                                stat.overflow = true;
                                return V::Kept;
                            }
                        }
                    }
                    ndc = Some((a, b, w));
                }
            }
        }
        if excluded {
            continue;
        }
        if !nonlinear {
            return V::Kept; // open piece on which all linear conditions hold
        }
        match nonlin_excl(fm, &g) {
            None => {
                stat.overflow = true;
                return V::Kept;
            }
            Some(true) => continue,
            Some(false) => {}
        }
        if let Some((a, b, w)) = ndc {
            if depth % 2 == 0 || g.len() == 1 {
                split_at(&g, a, b, w, &mut st, true, depth);
                continue;
            }
        }
        if k == 1 {
            return V::Kept;
        }
        // longest edge after normalising to coordinate sum 1 (heuristic choice only)
        let sums: Vec<f64> = g.iter().map(|w| w.iter().map(|&x| x as f64).sum::<f64>()).collect();
        let (mut ba, mut bb, mut bd) = (0, 1, -1.0);
        for a in 0..k {
            for b in a + 1..k {
                let d: f64 = (0..nc).map(|t| { let z = g[a][t] as f64 / sums[a] - g[b][t] as f64 / sums[b]; z * z }).sum();
                if d > bd {
                    bd = d;
                    ba = a;
                    bb = b;
                }
            }
        }
        let sa: i128 = g[ba].iter().sum();
        let sb: i128 = g[bb].iter().sum();
        let mut w = vec![0i128; nc];
        for t in 0..nc {
            match sb.checked_mul(g[ba][t]).and_then(|x| sa.checked_mul(g[bb][t]).and_then(|y| x.checked_add(y))) {
                Some(z) => w[t] = z,
                None => {
                    stat.overflow = true;
                    return V::Kept;
                }
            }
        }
        split_at(&g, ba, bb, w, &mut st, true, depth);
    }
    V::Excluded
}

// Some(true): excluded by a quadratic or cubic test; None: overflow
// The same tests for generators whose numbers are all below 2^34 in size: then the values of the linear forms are
// below 2^39 (coefficients at most 1, at most 2 terms for M_ij), products of three with all sums below 2^127, and no check for overflow is needed
// (the program is compiled with overflow checks all the same).  Otherwise nonlin_excl below is used.
fn nonlin_small(fm: &Forms, g: &Vec<Vec<i128>>) -> Option<bool> {
    let (nc, k, nl) = (fm.nc, g.len(), fm.lf.len());
    if !fm.quad.is_empty() || k > 8 || nl > 64 || g.iter().any(|w| w.iter().any(|x| x.abs() >= 1 << 34)) {
        return None;
    }
    let mut tv = [[0i64; 64]; 8];
    for l in 0..k {
        for f in 0..nl {
            tv[l][f] = if f < nc { g[l][f] as i64 } else { fm.lf[f].iter().zip(&g[l]).map(|(a, b)| a * *b as i64).sum() };
        }
    }
    for q in &fm.qterms {
        let mut allneg = true;
        'p: for l in 0..k {
            for l2 in l..k {
                let (u, w) = (&tv[l], &tv[l2]);
                let mut s: i128 = 0;
                for &(c, a, b) in q {
                    s += (u[a] as i128 * w[b] as i128 + w[a] as i128 * u[b] as i128) * c as i128;
                }
                if s > 0 {
                    allneg = false;
                    break 'p;
                }
            }
        }
        if allneg {
            return Some(true);
        }
    }
    if fm.minors.is_empty() {
        return Some(false);
    }
    let v = fm.mlin.len();
    let mut mg = [[0i64; 64]; 8];
    for l in 0..k {
        for i in 0..v {
            for j in 0..v {
                if !fm.mlin[i][j].is_empty() {
                    mg[l][i * v + j] = fm.mlin[i][j].iter().zip(&g[l]).map(|(a, b)| a * *b as i64).sum();
                }
            }
        }
    }
    // coefficient of t_a t_b t_c (a <= b <= c) of the determinant: sum over the distinct orders of (a,b,c)
    let det = |r: &[usize; 3], c: &[usize; 3], a: usize, b: usize, d: usize| -> i128 {
        let (x, y, z) = (&mg[a], &mg[b], &mg[d]);
        let e = |m: &[i64; 64], i: usize, j: usize| m[r[i] * v + c[j]] as i128;
        e(x, 0, 0) * (e(y, 1, 1) * e(z, 2, 2) - e(y, 1, 2) * e(z, 2, 1))
            - e(x, 0, 1) * (e(y, 1, 0) * e(z, 2, 2) - e(y, 1, 2) * e(z, 2, 0))
            + e(x, 0, 2) * (e(y, 1, 0) * e(z, 2, 1) - e(y, 1, 1) * e(z, 2, 0))
    };
    for (r, c) in &fm.minors {
        let (mut pos, mut neg) = (false, false);
        'm: for a in 0..k {
            for b in a..k {
                for d in b..k {
                    let x = if a == b && b == d {
                        det(r, c, a, a, a)
                    } else if a == b {
                        det(r, c, a, a, d) + det(r, c, a, d, a) + det(r, c, d, a, a)
                    } else if b == d {
                        det(r, c, a, b, b) + det(r, c, b, a, b) + det(r, c, b, b, a)
                    } else {
                        det(r, c, a, b, d) + det(r, c, a, d, b) + det(r, c, b, a, d) + det(r, c, b, d, a) + det(r, c, d, a, b) + det(r, c, d, b, a)
                    };
                    pos |= x > 0;
                    neg |= x < 0;
                    if pos && neg {
                        break 'm;
                    }
                }
            }
        }
        if pos != neg {
            return Some(true);
        }
    }
    Some(false)
}

fn nonlin_excl(fm: &Forms, g: &Vec<Vec<i128>>) -> Option<bool> {
    if let Some(r) = nonlin_small(fm, g) {
        if std::cfg!(feature = "crosscheck") {
            assert_eq!(Some(r), nonlin_big(fm, g));
        }
        return Some(r);
    }
    nonlin_big(fm, g)
}

fn nonlin_big(fm: &Forms, g: &Vec<Vec<i128>>) -> Option<bool> {
    let nc = fm.nc;
    let k = g.len();
    // values of the linear forms at the generators
    let nl = fm.lf.len();
    let mut tv = vec![0i128; k * nl];
    for l in 0..k {
        for f in 0..nl {
            tv[l * nl + f] = if f < nc { g[l][f] } else { dot(&fm.lf[f], &g[l])? };
        }
    }
    for q in &fm.qterms {
        let mut allneg = true;
        'p: for l in 0..k {
            for l2 in l..k {
                let mut s: i128 = 0;
                for &(c, a, b) in q {
                    let x = tv[l * nl + a].checked_mul(tv[l2 * nl + b])?.checked_add(tv[l2 * nl + a].checked_mul(tv[l * nl + b])?)?;
                    s = s.checked_add(x.checked_mul(c as i128)?)?;
                }
                if s > 0 {
                    allneg = false;
                    break 'p;
                }
            }
        }
        if allneg {
            return Some(true);
        }
    }
    for q in &fm.quad {
        // Q' w_l
        let mut qw: Vec<Vec<i128>> = Vec::with_capacity(k);
        for w in g {
            let mut r = vec![0i128; nc];
            for a in 0..nc {
                let mut s: i128 = 0;
                for b in 0..nc {
                    let c = q[a * nc + b];
                    if c != 0 {
                        s = s.checked_add((c as i128).checked_mul(w[b])?)?;
                    }
                }
                r[a] = s;
            }
            qw.push(r);
        }
        let mut allneg = true;
        'o: for l in 0..k {
            for l2 in l..k {
                let mut s: i128 = 0;
                for a in 0..nc {
                    s = s.checked_add(g[l][a].checked_mul(qw[l2][a])?)?;
                }
                if s > 0 {
                    allneg = false;
                    break 'o;
                }
            }
        }
        if allneg {
            return Some(true);
        }
    }
    if fm.minors.is_empty() {
        return Some(false);
    }
    // M at generators
    let v = fm.mlin.len();
    let mut mg: Vec<Vec<i128>> = vec![vec![0; v * v]; k];
    for l in 0..k {
        for i in 0..v {
            for j in 0..v {
                if !fm.mlin[i][j].is_empty() {
                    mg[l][i * v + j] = dot(&fm.mlin[i][j], &g[l])?;
                }
            }
        }
    }
    let perms: [([usize; 3], i128); 6] = [([0, 1, 2], 1), ([1, 2, 0], 1), ([2, 0, 1], 1), ([0, 2, 1], -1), ([2, 1, 0], -1), ([1, 0, 2], -1)];
    let mut coef = vec![0i128; k * k * k];
    for (r, c) in &fm.minors {
        for x in coef.iter_mut() {
            *x = 0;
        }
        for (p, s) in perms.iter() {
            for l1 in 0..k {
                let x1 = mg[l1][r[0] * v + c[p[0]]];
                if x1 == 0 {
                    continue;
                }
                for l2 in 0..k {
                    let x2 = mg[l2][r[1] * v + c[p[1]]];
                    if x2 == 0 {
                        continue;
                    }
                    let x12 = x1.checked_mul(x2)?;
                    for l3 in 0..k {
                        let x3 = mg[l3][r[2] * v + c[p[2]]];
                        if x3 == 0 {
                            continue;
                        }
                        let mut t = [l1, l2, l3];
                        t.sort_unstable();
                        let id = (t[0] * k + t[1]) * k + t[2];
                        coef[id] = coef[id].checked_add(x12.checked_mul(x3)?.checked_mul(*s)?)?;
                    }
                }
            }
        }
        let pos = coef.iter().any(|&x| x > 0);
        let neg = coef.iter().any(|&x| x < 0);
        if pos != neg {
            return Some(true);
        }
    }
    Some(false)
}

fn test(v: usize, e: &[E], m: usize, nonlinear: bool, limit: usize, stat: &mut Stat) -> V {
    match build(v, e, m, nonlinear) {
        None => V::Excluded,
        Some(fm) => decide(&fm, nonlinear, limit, stat),
    }
}

// ---------------- fast linear test (used inside the search) ----------------
// Same conditions as test(.., nonlinear = false): equations (1), no two colours equal on the whole
// solution space, and the strict linear inequalities.  A piece is stored by the values of the
// inequality forms at its generators (forms are linear, so values at W = a*w1 + b*w2 follow).
thread_local! { static POOL: std::cell::RefCell<Vec<i64>> = std::cell::RefCell::new(Vec::new()); }
// The loop at the end of lin_ok with 64-bit integers and one flat reusable stack: same order of pieces, same
// choices, same limit.  None (then the 128-bit loop is used) as soon as a number does not fit.
fn lin_fast(root: &Vec<Vec<i128>>, limit: usize) -> Option<bool> {
    let (k, nf) = (root.len(), root[0].len());
    let sz = k * nf;
    POOL.with(|pool| {
        let mut st = pool.borrow_mut();
        st.clear();
        for r in root {
            for &x in r {
                st.push(i64::try_from(x).ok()?);
            }
        }
        let mut g = vec![0i64; sz];
        let mut w = vec![0i64; nf];
        let mut nodes = 0;
        while !st.is_empty() {
            let top = st.len() - sz;
            g.copy_from_slice(&st[top..]);
            st.truncate(top);
            nodes += 1;
            if nodes > limit {
                return Some(true);
            }
            let mut split: Option<(usize, usize, usize)> = None;
            let mut dead = false;
            for f in 0..nf {
                let (mut pos, mut neg) = (usize::MAX, usize::MAX);
                for l in 0..k {
                    let x = g[l * nf + f];
                    if x > 0 {
                        pos = l;
                    } else if x < 0 {
                        neg = l;
                    }
                }
                if pos == usize::MAX {
                    dead = true;
                    break;
                }
                if neg != usize::MAX && split.is_none() {
                    split = Some((f, pos, neg));
                }
            }
            if dead {
                continue;
            }
            let (f, pa, pb) = match split {
                None => return Some(true),
                Some(s) => s,
            };
            let (fa, fb) = (g[pa * nf + f] as i128, g[pb * nf + f] as i128);
            let mut gg: i128 = 0;
            let mut big = [0i128; 160];
            for t in 0..nf {
                let z = fa * g[pb * nf + t] as i128 - fb * g[pa * nf + t] as i128; // |z| < 2^127
                big[t] = z;
                if gg != 1 {
                    gg = gcd(gg, z);
                }
            }
            for t in 0..nf {
                w[t] = i64::try_from(if gg > 1 { big[t] / gg } else { big[t] }).ok()?;
            }
            let at = st.len();
            st.extend_from_slice(&g);
            st[at + pa * nf..at + pa * nf + nf].copy_from_slice(&w);
            let at = st.len();
            st.extend_from_slice(&g);
            st[at + pb * nf..at + pb * nf + nf].copy_from_slice(&w);
        }
        Some(false)
    })
}

const MC: usize = 16;
fn lin_ok(v: usize, e: &[E], m: usize, limit: usize) -> bool {
    let mut cid = [255u8; 64];
    let mut nc = 0usize;
    for c in 0..v {
        cid[c] = c as u8;
        nc += 1;
    }
    for x in e {
        for t in 0..2 {
            let c = x[t] as usize;
            if cid[c] == 255 {
                cid[c] = nc as u8;
                nc += 1;
            }
        }
    }
    let _ = m;
    // equations
    let mut a = [[0i128; MC]; 24];
    let mut ent = [(0usize, 0usize, 0usize, 0usize); 24];
    let mut nr = 0;
    {
        let (mut i, mut j) = (0usize, 1usize);
        for x in e {
            let (p, q) = (cid[x[0] as usize] as usize, cid[x[1] as usize] as usize);
            a[nr][p] += 2;
            a[nr][q] += 2;
            a[nr][i] -= 1;
            a[nr][j] -= 1;
            ent[nr] = (i, j, p, q);
            nr += 1;
            i += 1;
            if i == j {
                i = 0;
                j += 1;
            }
        }
    }
    // fraction-free reduced echelon form
    let mut piv = [usize::MAX; MC];
    let mut ispiv = [false; MC];
    let mut r = 0;
    for col in 0..nc {
        let k = match (r..nr).find(|&k| a[k][col] != 0) {
            Some(k) => k,
            None => continue,
        };
        a.swap(r, k);
        if a[r][col] < 0 {
            for t in 0..nc {
                a[r][t] = -a[r][t];
            }
        }
        let pr = a[r];
        for i in 0..nr {
            if i != r && a[i][col] != 0 {
                let f = a[i][col];
                let mut g = 0;
                for t in 0..nc {
                    a[i][t] = a[i][t] * pr[col] - pr[t] * f;
                    g = gcd(g, a[i][t]);
                }
                if g > 1 {
                    for t in 0..nc {
                        a[i][t] /= g;
                    }
                }
            }
        }
        piv[r] = col;
        ispiv[col] = true;
        r += 1;
    }
    let mut dl: i128 = 1;
    for ri in 0..r {
        let d = a[ri][piv[ri]];
        dl = dl / gcd(dl, d) * d;
    }
    let mut basis = [[0i128; MC]; MC];
    let mut k = 0;
    for f in 0..nc {
        if ispiv[f] {
            continue;
        }
        let w = &mut basis[k];
        w[f] = dl;
        for ri in 0..r {
            w[piv[ri]] = -a[ri][f] * (dl / a[ri][piv[ri]]);
        }
        let g = w[..nc].iter().fold(0, |g, &x| gcd(g, x));
        for t in 0..nc {
            w[t] /= g;
        }
        k += 1;
    }
    if k == 0 {
        return false;
    }
    for p in 0..nc {
        for q in p + 1..nc {
            if (0..k).all(|l| basis[l][p] == basis[l][q]) {
                return false;
            }
        }
    }
    // inequality forms evaluated at the basis vectors
    let form_vals = |w: &[i128; MC], out: &mut Vec<i128>| {
        out.clear();
        for c in 0..nc {
            out.push(w[c]);
        }
        for c in 0..v - 1 {
            out.push(w[c + 1] - w[c]);
        }
        for t in 0..nr {
            let (i, j, p, q) = ent[t];
            out.push(w[j] - w[p]);
            out.push(w[j] - w[q]);
            let mm = w[p] - w[q];
            out.push(4 * w[i] + w[j] + 4 * mm);
            out.push(4 * w[i] + w[j] - 4 * mm);
            out.push(w[i] + 4 * w[j] + 4 * mm);
            out.push(w[i] + 4 * w[j] - 4 * mm);
        }
    };
    let mut root: Vec<Vec<i128>> = vec![];
    for l in 0..k {
        let mut o = vec![];
        form_vals(&basis[l], &mut o);
        root.push(o);
    }
    let nf = root[0].len();
    if let Some(r) = lin_fast(&root, limit) {
        return r;
    }
    let mut st: Vec<Vec<Vec<i128>>> = vec![root];
    let mut nodes = 0;
    while let Some(g) = st.pop() {
        nodes += 1;
        if nodes > limit {
            return true;
        }
        let kk = g.len();
        let mut split: Option<(usize, usize, usize)> = None;
        let mut dead = false;
        for f in 0..nf {
            let (mut pos, mut neg) = (usize::MAX, usize::MAX);
            for l in 0..kk {
                if g[l][f] > 0 {
                    pos = l;
                } else if g[l][f] < 0 {
                    neg = l;
                }
            }
            if pos == usize::MAX {
                dead = true;
                break;
            }
            if neg != usize::MAX && split.is_none() {
                split = Some((f, pos, neg));
            }
        }
        if dead {
            continue;
        }
        let (f, pa, pb) = match split {
            None => return true,
            Some(s) => s,
        };
        // W = f(a) w_b - f(b) w_a  (both coefficients > 0), only the two full-dimensional halves
        let (fa, fb) = (g[pa][f], g[pb][f]);
        let mut w = vec![0i128; nf];
        let mut gg = 0;
        for t in 0..nf {
            let z = match fa.checked_mul(g[pb][t]).and_then(|x| fb.checked_mul(g[pa][t]).and_then(|y| x.checked_sub(y))) {
                Some(z) => z,
                None => return true,
            };
            w[t] = z;
            gg = gcd(gg, z);
        }
        if gg > 1 {
            for t in 0..nf {
                w[t] /= gg;
            }
        }
        let mut p1 = g.clone();
        p1[pa] = w.clone();
        let mut p2 = g;
        p2[pb] = w;
        st.push(p1);
        st.push(p2);
    }
    false
}

// ---------------- growth ----------------
struct Ctx {
    m: usize,
    comb: Comb,
    lin_limit: usize,
    slow: bool,
    pnl: usize,
}

fn extend(ctx: &Ctx, parent: &[E], v: usize, cur: &mut Vec<E>, out: &mut HashSet<Vec<E>>, nodes: &mut usize) {
    // cur = parent + chosen entries for the new vector v (index), pairs (i, v), i = cur.len() - parent.len()
    let m = ctx.m as u8;
    let i = cur.len() - parent.len();
    if i == v {
        let c = canon(cur, v + 1, m);
        out.insert(c);
        return;
    }
    let j = v;
    let mut nmax: u8 = m; // next new colour id
    for x in cur.iter() {
        for t in 0..2 {
            if x[t] >= m && x[t] + 1 > nmax {
                nmax = x[t] + 1;
            }
        }
    }
    let mut opts: Vec<u8> = (0..j as u8).collect();
    for c in m..=nmax {
        opts.push(c);
    }
    // opts = S colours 0..j-1, old other colours m..nmax-1, the new colour nmax
    // sign of p_v: the first entry of this layer with two different colours is (smaller id, larger id),
    // unless both colours are new (then the renaming makes both orientations look alike)
    let oriented = cur[parent.len()..].iter().any(|x| x[0] != x[1]);
    for &p in &opts {
        let mut qopts = opts.clone();
        if p == nmax {
            qopts.push(nmax + 1); // a second new colour, named after the first
        }
        for &q in &qopts {
            if !oriented && p > q && p < nmax {
                continue; // both present before this entry, or q old and p new: use the other sign of p_v
            }
            if !oriented && p == nmax && q < nmax {
                continue; // p new, q old: the other sign of p_v gives (q, new)
            }
            cur.push([p, q]);
            *nodes += 1;
            if ctx.comb.ok(cur, v + 1) {
                let keep = if ctx.pnl > 0 && v >= 4 && i >= 1 { // extra tests of incomplete patterns pay off from the 5th vector on
                    lin_ok(v + 1, cur, ctx.m, ctx.lin_limit) && {
                        let mut st = Stat { nodes: 0, overflow: false, limit: false };
                        test(v + 1, cur, ctx.m, true, ctx.pnl, &mut st) == V::Kept
                    }
                } else if ctx.slow {
                    let mut st = Stat { nodes: 0, overflow: false, limit: false };
                    test(v + 1, cur, ctx.m, false, ctx.lin_limit, &mut st) == V::Kept
                } else {
                    lin_ok(v + 1, cur, ctx.m, ctx.lin_limit)
                };
                if keep {
                    extend(ctx, parent, v, cur, out, nodes);
                }
            }
            cur.pop();
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let m: usize = args[1].parse().unwrap();
    let th: usize = args[2].parse().unwrap();
    let limit: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(4000);
    let use_mult = !args.iter().any(|s| s == "noMult");
    let ctx = Ctx { m, comb: Comb { m, use_mult }, lin_limit: 400, slow: args.iter().any(|s| s == "slow"), pnl: args.iter().find(|s| s.starts_with("pnl=")).map(|s| s[4..].parse().unwrap()).unwrap_or(0) };
    let t0 = Instant::now();
    let mut level: Vec<Vec<E>> = vec![vec![]];
    let mut v0 = 1;
    // start=FILE,V : continue from a list of patterns on V vectors written by out= (any list that contains
    // every realisable pattern up to equivalence is a valid start; the lists written by this program are such lists)
    if let Some(a) = args.iter().find(|s| s.starts_with("start=")) {
        let (f, vv) = a[6..].split_once(',').unwrap();
        let vv: usize = vv.parse().unwrap();
        level = std::fs::read_to_string(f).unwrap().lines().filter(|l| l.starts_with("KEPT")).map(|l| {
            let b = l.split_once(' ').unwrap().1;
            let nums: Vec<u8> = b.split(|c: char| !c.is_ascii_digit()).filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
            nums.chunks(2).map(|c| [c[0], c[1]]).collect()
        }).collect();
        for p in &level {
            assert_eq!(p.len(), vv * (vv - 1) / 2);
        }
        v0 = vv;
        println!("start: {} patterns on {} vectors from {}", level.len(), vv, f);
    }
    for v in v0..m {
        // generate canonical patterns on v+1 vectors
        let next = AtomicUsize::new(0);
        let all: Mutex<HashSet<Vec<E>>> = Mutex::new(HashSet::new());
        let dfsnodes = AtomicUsize::new(0);
        std::thread::scope(|s| {
            for _ in 0..th {
                s.spawn(|| {
                    let mut loc: HashSet<Vec<E>> = HashSet::new();
                    let mut nn = 0usize;
                    loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= level.len() {
                            break;
                        }
                        if k % 5000 == 0 {
                            eprintln!("level {}: extend {}/{} t={:.1}s", v + 1, k, level.len(), t0.elapsed().as_secs_f64());
                        }
                        let mut cur = level[k].clone();
                        extend(&ctx, &level[k], v, &mut cur, &mut loc, &mut nn);
                    }
                    dfsnodes.fetch_add(nn, Ordering::Relaxed);
                    all.lock().unwrap().extend(loc);
                });
            }
        });
        let tdfs = t0.elapsed().as_secs_f64();
        let mut cands: Vec<Vec<E>> = all.into_inner().unwrap().into_iter().collect();
        cands.sort();
        // full test.  With cert=PREFIX, patterns listed in PREFIX_m{m}_v{v+1}.txt are kept without a test
        // (keeping is always allowed, so this cannot hide a realisation); all others are tested.
        let listed: HashSet<Vec<E>> = match args.iter().find(|s| s.starts_with("cert=")) {
            None => HashSet::new(),
            Some(p) => std::fs::read_to_string(format!("{}_m{}_v{}.txt", &p[5..], m, v + 1))
                .unwrap_or_default()
                .lines()
                .filter(|l| l.starts_with("KEPT"))
                .map(|l| {
                    let b = l.split_once(' ').unwrap().1;
                    let nums: Vec<u8> = b.split(|c: char| !c.is_ascii_digit()).filter(|x| !x.is_empty()).map(|x| x.parse().unwrap()).collect();
                    nums.chunks(2).map(|c| [c[0], c[1]]).collect()
                })
                .collect(),
        };
        let nlisted = AtomicUsize::new(0);
        let next = AtomicUsize::new(0);
        let kept: Mutex<Vec<Vec<E>>> = Mutex::new(vec![]);
        let (ov, lim, tn) = (AtomicUsize::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
        std::thread::scope(|s| {
            for _ in 0..th {
                s.spawn(|| {
                    let mut loc = vec![];
                    loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= cands.len() {
                            break;
                        }
                        if k % 100000 == 0 {
                            eprintln!("level {}: test {}/{} t={:.1}s", v + 1, k, cands.len(), t0.elapsed().as_secs_f64());
                        }
                        let mut st = Stat { nodes: 0, overflow: false, limit: false };
                        if listed.contains(&cands[k]) {
                            nlisted.fetch_add(1, Ordering::Relaxed);
                            loc.push(cands[k].clone());
                            continue;
                        }
                        if test(v + 1, &cands[k], m, true, limit, &mut st) == V::Kept {
                            loc.push(cands[k].clone());
                            if st.overflow {
                                ov.fetch_add(1, Ordering::Relaxed);
                            }
                            if st.limit {
                                lim.fetch_add(1, Ordering::Relaxed);
                            }
                        }
                        tn.fetch_add(st.nodes, Ordering::Relaxed);
                    }
                    kept.lock().unwrap().extend(loc);
                });
            }
        });
        let mut kept = kept.into_inner().unwrap();
        kept.sort();
        if !listed.is_empty() || args.iter().any(|s| s.starts_with("cert=")) {
            println!("  certificate list: {} entries, {} candidates kept from the list without a test, {} kept after a test",
                listed.len(), nlisted.load(Ordering::Relaxed), kept.len() - nlisted.load(Ordering::Relaxed));
        }
        println!(
            "m={} level {} vectors: dfs nodes {} (done at t={:.1}s), canonical candidates {}, pieces {}, kept {} (kept by limit {}, by overflow {})  t={:.1}s",
            m, v + 1, dfsnodes.load(Ordering::Relaxed), tdfs, cands.len(), tn.load(Ordering::Relaxed), kept.len(),
            lim.load(Ordering::Relaxed), ov.load(Ordering::Relaxed), t0.elapsed().as_secs_f64()
        );
        if kept.len() <= 40 || v + 1 == m {
            for p in &kept {
                println!("KEPT{} {:?}", v + 1, p);
            }
        }
        if let Some(pfx) = args.iter().find(|s| s.starts_with("out=")) {
            use std::io::Write;
            let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{}_m{}_v{}.txt", &pfx[4..], m, v + 1)).unwrap());
            for p in &kept {
                writeln!(f, "KEPT{} {:?}", v + 1, p).unwrap();
            }
        }
        level = kept;
        if level.is_empty() {
            break;
        }
    }
    println!("final: {} patterns on {} vectors kept; time {:.1}s", level.len(), m, t0.elapsed().as_secs_f64());
}
