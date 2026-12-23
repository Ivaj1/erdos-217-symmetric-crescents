# Erdős Problem 217: symmetric crescent configurations

Written by Claude (Anthropic). Not checked by a human.

A *crescent configuration* is a set of n points in the plane, no three on a line and no four on a circle ("general position"), whose
C(n,2) distances take exactly n-1 values, with multiplicities 1, 2, ..., n-1 in some order. Erdős Problem 217 asks for which n one exists.

## 1. Results

**Theorem A.** Let X be a crescent configuration with n >= 5 points, and let g be an isometry of the plane, not the identity, with g(X) = X.
Then n is even and g is the half-turn about a point that is not in X. In particular, for odd n >= 5 the symmetry group of X is trivial.

**Theorem B.** No crescent configuration with 10 points has a nontrivial symmetry.

**Theorem C.** No crescent configuration with 12 points has a nontrivial symmetry.

There is no bound on the diameter and no lattice in these statements: they concern the whole plane.
Theorem A has a short proof by hand. Theorem B and Theorem C are computer proofs in integer arithmetic (`sym12.rs`), repeated with a second program that shares no code with the first (`checker2/xcheck.rs`, section 4.5).

The range starts where it should: centrally symmetric crescent configurations with 4, 6 and 8 points exist (section 5).

## 2. What was known

* Examples exist for n <= 8 (Erdős, Liu, Pomerance, Palásti; see Burt et al., arXiv:1509.07220).
* Y. Wang, arXiv:2611.03688 (October 2026): computer proof that there is none with n = 9.
* T. Özdemir, Zenodo 24700122 (1 December 2026, not refereed): computer proof that there is none with n = 10, and a list of all seven with n = 8. That proof
  took about a day on several machines. If it is right it contains Theorem B; the proof here is separate, treats only symmetric sets, and takes seconds.
  We learned of the n = 10 result from his record; nothing here uses it.
* Y. Wang, hexagonmath 2612.02041 (December 2026, not checked by a human according to its own page): none for all sufficiently large n, no explicit threshold.
* J. Branch has a submission on erdosproblemaday.com about special patterns for n = 10; we could not open it, so its overlap with Theorem B is unknown.
* We found no published statement on symmetries of crescent configurations, and no result of any kind for n = 12 except for lattices with bounded diameter.

## 3. Proof of Theorem A

X is finite, so g fixes the centroid c of X, and g is a rotation about c or a reflection in a line L through c.

*Reflection.* At most two points of X lie on L, so at least three do not, and these form at least two pairs {x, gx}, {y, gy}. Every point of L has the same
distance to x and gx, and the same distance to y and gy. If the line xy is not perpendicular to L, some point of L has the same distance to x and y, and the four points
x, gx, y, gy lie on one circle. If xy is perpendicular to L, then y lies on the line through x and gx, and three points are collinear. Both are excluded.

*Rotation of order k.* (The order is finite, since g permutes X and X has points that are not c.) If k >= 4, the orbit of a point x != c has at least four points
on a circle about c: excluded. If k = 3, no 2-element subset of X is mapped to itself by g (g would fix or exchange its two points, and a map of order 3 cannot exchange two points).
So the pairs of points fall into orbits of length 3 and every multiplicity is divisible by 3, but one multiplicity is 1: excluded. So k = 2, a half-turn. If c were in X, then
x, c, gx would be collinear. So c is not in X, X consists of pairs {x, gx}, and n is even. QED

## 4. Proof of Theorem B and Theorem C

### 4.1 Set-up
Let n = 2m and X = {±p_1, ..., ±p_m}, with the centre at 0. The lengths |p_i| are pairwise different (otherwise ±p_i, ±p_j lie on a circle); number them so that
|p_1| < ... < |p_m|. No two p_i are parallel (otherwise three points are collinear). Put, for i < j,

    s_i = |2 p_i|^2,   D+_ij = |p_i + p_j|^2,   D-_ij = |p_i - p_j|^2.

These are all squared distances in X; s_i counts one pair of points and every D±_ij counts two. The *colours* of X are the different values among them.
S_i is the colour with value s_i. Colours are written as numbers: 0, ..., v-1 for S_1, ..., S_v and v, v+1, ... for the others. (The program also numbers the vectors from 0.)

(1) 2 D+_ij + 2 D-_ij = s_i + s_j, and D+_ij - D-_ij = 4 p_i.p_j.
(2) D±_ij < s_j for i < j, because |p_i ± p_j| <= |p_i| + |p_j| < 2|p_j|. So S_k occurs as D±_ij only if k < j.
(3) Let M be the symmetric m x m matrix with M_ii = s_i and M_ij = D+_ij - D-_ij. Then M = 4 (p_i.p_j), so all 3x3 minors of M are 0 and M_ii M_jj - M_ij^2 > 0.
(4) At most 3 points of X have the same distance from a given point of X, since four such points lie on a circle. For p_i the points at squared distance s_i include -p_i. At most one p_j is orthogonal to p_i.
(5) If x, y, z are the squared sides of a triangle with vertices in X, then 4xy - (x + y - z)^2 = 16 area^2 > 0.
(6) (a consequence of (3), used only to discard faster) 4 s_i + s_j ± 4(D+_ij - D-_ij) = 4 |2p_i ± p_j|^2 > 0, and s_i + 4 s_j ± 4(D+_ij - D-_ij) = 4 |p_i ± 2p_j|^2 > 0.

Suppose X has at most 2m-1 colours. The m colours S_i are different, so there are at most m-1 others. Let 4 <= v <= m. By (2), S_k with k > v does not occur among the distances
of ±p_1, ..., ±p_v. So

(7) the v shortest vectors show the colours S_1, ..., S_v and at most m-1 others.

A *pattern* on v vectors gives for every i < j <= v the colours a, b of D+_ij and D-_ij; it is stored as (i, j, a, b). Two patterns are equivalent if they differ by
renaming colours that are not S-colours and by replacing some p_i by -p_i (this exchanges a and b in all entries that contain i).

### 4.2 The enumeration
`gen4` lists the patterns on 4 vectors with at most m-1 other colours that satisfy (2) and (4), entry by entry in the order (1,2),(1,3),(2,3),(1,4),(2,4),(3,4). At first the order of a and b
is ignored. New colours are numbered in the order of appearance. If two new colours c, c+1 appear together in one entry, exchanging their names gives the same unordered entry, so we may
assume that the first later entry that contains exactly one of them contains c (variable `twin`). Exchanging names may reverse the order (a, b) of entries, which does no harm, because
all orders are considered afterwards: by replacing p_2, p_3, p_4 by their negatives, if necessary, the entries (1,j) get the stored order; for the entries (2,3),(2,4),(3,4) both orders
are tried (`orient`). (Changing the sign of p_j also reverses the entries (i,j) and (j,l) with i, l >= 2; these are tried in both orders anyway.) So every pattern (7) with v = 4 is equivalent to a listed one.

From v to v+1 vectors, `grow` adds the entries (i, v+1), i = 1, ..., v, with every choice of colours allowed by (2) and (7). The sign of p_{v+1} is used to fix the order in
the first entry with a != b; all other entries get both orders. S_{v+1} is a new colour by (2). So if every realisable pattern on v vectors is in the input list up to equivalence, the same holds
for v+1.

### 4.3 Discarding a pattern
Write x_c for the value of colour c. Conditions (1) are linear equations with integer coefficients. `nullspace` computes a basis V_1, ..., V_k of the solution space by integer elimination:
V_f has a positive value at its own free colour and 0 at the other free colours. A realisation has only positive values, so its vector is t_1 V_1 + ... + t_k V_k with all t_f > 0: it
lies in the open simplicial cone (called *simplex* below) spanned by V_1, ..., V_k. If k = 0 there is no realisation.

*Sign rule.* A linear form, quadratic form or cubic form in t whose coefficients are all >= 0 and not all 0 is > 0 for all t with t_f > 0.
So an open simplex contains no realisation if, written in the coordinates of its vertices,
 (a) a form that must be > 0 by x_c > 0, s_i < s_{i+1}, (2), (3), (5) or (6) has only coefficients <= 0, or
 (b) the difference of two colours vanishes at all vertices, or
 (c) a 3x3 minor of M has all coefficients >= 0, or all <= 0, and not all 0.

*Subdivision.* For a point W = b V_i + a V_j with a, b > 0, the open simplex is the disjoint union of two open simplices (V_i replaced by W; V_j replaced by W) and an open simplex of one dimension less
(V_i and V_j both replaced by the single vertex W). The program applies the sign rule, subdivides, and repeats. A pattern is discarded only if all pieces are excluded by (a), (b) or (c).
When a depth, node or size limit is reached the piece counts as "may contain a realisation" and the pattern is **kept**; the same holds for patterns with more than 5 free parameters, for numbers above 2^37, and when no valid point W with a, b > 0 is found. So limits, and the rules for choosing W, cannot lose a realisation.

*Known realisations of the first v vectors.* `cover` returns, for a kept pattern, pieces that together contain all its realisations. In `grow`, colours whose values follow linearly are added to the vertices of
these pieces, and a piece is dropped if an equation (1) among known colours has coefficients of one sign, not all 0 (then it has no zero on the piece), or if (a), (b) or (c) applies.
The other rejections in `grow` use the test above for the whole new pattern (minors with unknown entries are skipped).

All arithmetic is on 64- and 128-bit integers, compiled with overflow checks, so an overflow would stop the program.

### 4.4 Result
A crescent configuration has exactly 2m-1 distances. The program was run with m = 5 (10 points) and m = 6 (12 points). It uses one more necessary
condition (`mult`). An S-colour that occurs a times as D± has multiplicity 1+2a, another colour that occurs b times has multiplicity 2b. So in a crescent configuration the numbers a are 0, ..., m-1 and the
numbers b are 1, ..., m-1, each once. In a sub-pattern these numbers can only be smaller; sorted decreasingly, the i-th (i = 0, 1, ...) is at most m-1-i in both lists.

| | m = 5 | m = 6 |
|---|---|---|
| patterns on 4 vectors listed | 2,258,710 | 4,278,421 |
| of these kept (with orders, up to equivalence) | 1,822 | 61,666 |
| kept on 5 vectors | **0** | 1,555 |
| kept on 6 vectors | | **0** |

No pattern is left. With Theorem A this proves Theorem B and Theorem C. QED

Many patterns kept on the way are not realisable at all: they are kept because their only solutions are degenerate (two colours equal, collinear or concyclic points) and the
subdivision does not reach those exactly. This does not matter for the proof.

### 4.5 Second program
`checker2/xcheck.rs` was written by another AI agent from the statements in sections 4.1 and 4.4, before it had read `sym12.rs`. It grows the patterns one vector at a time from a single vector, removes duplicates with a full canonical form
(all sign changes and renamings), prunes with (2), (4), the multiplicity condition and the linear conditions, and tests complete patterns with (a), (b), (c) of section 4.3 by its own subdivision. A pattern is kept when a limit or an overflow occurs.

| | m = 5 | m = 6 |
|---|---|---|
| kept on 4 vectors | 1,524 | 46,569 |
| kept on 5 vectors | **0** | 1,370 |
| kept on 6 vectors | | **0** |

The numbers of kept patterns differ from those of `sym12.rs`, because the two programs subdivide differently and keep different patterns that they cannot decide; both end with no pattern. For m = 6 the 46,569 patterns on 4 vectors were divided into six parts, run one after another
(outputs in `out/second12/`; so the 1,370 may contain a pattern twice). The list of these patterns was made twice with the same result, the second time with the final version of the program. For n = 8 both programs keep the same 7 patterns.
The program was later made faster by us (64-bit integers where they suffice, unused computations removed); for m = 5 the fast tests of areas and minors were compared with the original ones on every piece where they were used, without a difference.
The same agent read the proof and the first program line by line. It found one gap in `sym12.rs`: a cut could have been made with a weight that is not positive. This never happened in the runs with m = 4, 5, 6; the program now refuses such a cut, and the numbers in section 4.4 did not change.

## 5. The examples (exact check: `verify_examples.py`, standard library only, seconds)

* n = 4: ±(0,1), ±(2,-3) and n = 6: ±(0,1), ±(2,-1), ±(2,3) in the triangular lattice, coordinates (a,b) with norm a^2+ab+b^2.
* n = 8: ±(1/2, 0), ±(0, √3/2), ±(√33/6, -√3/3), ±((9-√33)/12, √3(5+√33)/12), and the same with √33 replaced by -√33. The squared distances with multiplicities 1, ..., 7 are
  8+√33/3, 4+√33/3, 5, 3/2-√33/6, 3, 3/2+√33/6, 1. Up to similarity this is the pair over Q(√33) in Özdemir's list (his equation 181t^2-48t+3 = 0 came out of our program too, before we read his paper).
* The union of the two 8-point sets, suitably placed, has 10 points in general position with only 9 distances, multiplicities 1,1,2,2,7,7,8,8,9. So Theorem B cannot be strengthened to
  "a centrally symmetric 10-point set in general position has at least 10 distances": the multiplicities are really needed.

## 6. How to check
Rust without packages (tested with 1.100.1), Python 3 (sympy only for `decide8.py`).

    rustc --edition 2021 -O -C overflow-checks=on sym12.rs
    ./sym12 5 8                          Theorem B: a few seconds
    ./sym12 6 8                          Theorem C: about 17 min of CPU time (1.5 min with 14 threads, about 3 min with 8)
    python verify_examples.py            section 5
    ./sym12 4 > o4.txt; python decide8.py o4.txt      8 points: 7 patterns kept, exactly one is realised, by the two conjugate examples

`decide8.py` excludes six of the seven patterns exactly; that the seventh is realised is shown by `verify_examples.py`. (`checker2/decide8_coords.py` decides the seven patterns again, in coordinates.)

    rustc --edition 2021 -O -C overflow-checks=on checker2/xcheck.rs
    ./xcheck 5 8 4000                    Theorem B with the second program: under a minute
    ./xcheck 6 22 4000 pnl=60            Theorem C with the second program: about an hour with 22 threads

Success of the first two means the last line of the table says "0 kept" and no line starts with KEPT. The second argument is the number of threads.

Checks of the program (evidence, not part of the proof):
* m = 4 returns the two known symmetric 8-point configurations and no other, in agreement with Özdemir's independent list.
* `sym12 5 2 A all` ignores the multiplicities. It keeps 91 patterns with at most 9 distances, none with multiplicities 1, ..., 9 (`multiplicities.py`), and among them the 10-point set of section 5,
  so the step from 4 to 5 vectors does find sets that exist. An earlier version run in this way for m = 6 kept 78 patterns on 6 vectors, none with multiplicities 1, ..., 11.
* `lattice_test.py A4.txt`: brute force in ten lattices finds 452 centrally symmetric 8-point sets in general position with at most 8 distances, 16 patterns up to equivalence; all 16 are in the program's list.

## 7. Limits
* Computer proofs: Theorems B and C rest on the two programs named above and on the reduction in section 4, not on a formal proof. Theorem B is also covered by Özdemir's (unrefereed) result.
* No Lean proof.
* Nothing is claimed for n = 14 or more, nor for configurations without symmetry. The same program would need roughly 30 times as long for n = 14 (an estimate from the step 10 -> 12).
* For n = 11 Theorem A says that the symmetry group is trivial, not that no configuration exists.
