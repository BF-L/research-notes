# Permutation caps modulo 26 have at most 22 points

**Latest result (2027-01-01):** [Version 20](v20/) improves the bound to **18 ≤ σ(26) ≤ 20**, with a fully checked seven-module Lean project and independent clean replay. [Version 21](v21/) and the previous bound 22 below remain available for historical comparison.

Let σ(26) be the largest size of a subset of (ℤ/26ℤ)² whose two coordinate projections are each injective and with no three distinct points on one line. Lines are translates of cyclic subgroups with generator (a,b) satisfying gcd(a,b,26)=1. Kurz [1, Table 7] records 18 ≤ σ(26) ≤ 24. We prove σ(26) ≤ 22. We use the previously recorded lower bound only for context. The exact value remains undetermined by this argument.

## Proof

Suppose there are at least 23 points and retain any 23. Color them by the four parity pairs, viewed as the vertices of a square. Reduce their coordinates modulo 13.

**Two colors.** Any triple from two colors projects to a triple with nonzero affine determinant. Otherwise choose a line through the images over F₁₃, even when some coincide. The two colors lie on a line over F₂. Combine the origins, nonzero directions and individual parameters by CRT. The resulting direction is primitive modulo 26, contradicting the cap property. In particular a pair of colors containing at least three points projects injectively.

Each pair has at most 14 points. Indeed, among any 15 projected points each first-coordinate fiber has size at most two. Some fiber is a singleton. The other 14 points give distinct finite slopes from that singleton in F₁₃, an impossibility. Thus each pair has at least 23−14=9 points by complementation. All four projected color sets are pairwise disjoint. Adjacent colors have a common coordinate parity, so that coordinate remains injective modulo 13 by CRT. Their union can be extended by the corresponding vertical or horizontal point at infinity, since no secant has that direction.

**Choosing a center.** Write a for a largest class, b,c for its neighbors and d for its opposite. Then 6 ≤ a ≤ 9, using 23+2a ≤ 42. We want two of a+b ≥ 12, a+c ≥ 12 and a+d ≥ 13. Both adjacent tests cannot fail since then 23 ≤ 22−a+d ≤ 22. If just one adjacent test fails, say a+c ≤ 11, and a+d ≤ 12, then 23 ≤ 23−a+b ≤ 23. Equality forces b=a, a+c=11 and a+d=12. Switch the center to b. Its neighbors a,d now both pass. This handles tied maxima without a fixed tie-breaking convention.

**Two arcs.** In each chosen pair take 13 points retaining the entire center, adjoining the allowed point at infinity when the pair has size 12. The two projective arcs share at least six affine points. Their intersection has size at most 9+2=11 by disjointness outside the center in the affine chart. Thus their union has at least 15 points.

**One frame and a finite certificate.** Choose the same four shared points in both arcs. The first three are a basis and the fourth has no zero coordinate in that basis. An invertible linear transformation followed by diagonal rescaling sends the four projective points to the three coordinate axes and (1,1,1). Normalize each image by its last nonzero coordinate. This map is injective on the entire original union since the original representatives are affine with last coordinate 1 or distinct coordinate directions at infinity. It preserves the arc property. Every other point is (x,y,1) with x,y outside {0,1} and x≠y, by avoiding the six frame secants. There are 110 candidates. Fix any common fifth point p among them.

The Lean certificate uses arithmetic modulo 13. Arc13.verify starts with the frame and takes nine further candidates in list order. When x is selected, it filters later candidates y by requiring nonzero determinant with x and every previously selected point. A branch with too few remaining candidates is skipped. Arc13.sound and Arc13.unordered show that every arc under consideration is covered. At every completed selection the check succeeds for a conic aXY+bXZ+cYZ=0 with 2abc≠0 through all 13 points. For a head point (x,y,1) the coefficients are (x−y,y−xy,xy−x).

Arc13.table checks all 13³ coefficient triples. For each with 2abc≠0 and a+b+c=0 and each pool point p on the conic, all its points in the pool or frame lie in the canonical list obtained from p by the same formula, of length at most 14. Consequently both arcs lie in the same list of length at most 14, contradicting the union bound of 15. This proves the claim.

## Reproduction and trust

The standalone source Cap26.lean imports Mathlib. In a Mathlib v4.24.0 checkout with its dependencies and compiled imports available, run `bash /path/to/check.sh` from the checkout root. The recorded run used Lean 4.24.0 commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b, x86_64 Linux. The cache's lake-manifest.json SHA256 was d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8.

The final theorem is `Cap26.permutation_cap_le22 {l : List Pt} (h : Cap l) : l.length ≤ 22`. The source includes the definition of aligned and prints Cap, Pt and the final axiom list. The reductions raw and transport22 use propext, Classical.choice and Quot.sound. The final theorem additionally relies on Lean.ofReduceBool and Lean.trustCompiler through native_decide for the search, list distinctness and conic table. Recompilation requires trust in Lean's native compiler. There are no user axioms or admitted results. The local ZMod field instance adapts Mathlib.Algebra.Field.ZMod (Chris Hughes, Apache-2.0).

[1] S. Kurz, [arXiv:1401.4333](https://arxiv.org/abs/1401.4333), Table 7.

## Status

AI-assisted research note, not peer reviewed. The exact bound 22 above is machine-checked with the stated compiler trust; its source was independently recompiled in a fresh directory. A limited search did not identify an earlier published bound of 22 for this specific quantity, but global priority is not asserted. Corrections and pointers to earlier work are welcome. See [license scope](LICENSE.md).
