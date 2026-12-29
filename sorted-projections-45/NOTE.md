# Certificate and proof of scope

Let a report for direction $`d_j`$ be the multiset of scalar products with that direction. Equality of two reports for two $`n`$-point multisets means that there is a permutation $`a_j`$ satisfying
$`\langle d_j,x_i\rangle=\langle d_j,y_{a_j(i)}\rangle`$ for each row $`i`$. Allow ties and repeated points.

A generic list of seven directions in three dimensions is full spark (all three-element sublists are independent). If the same row-partner pair appears at least three times, those equations force the two points to coincide. Remove one copy on each side and repeat. For $`n\le3`$, some pair occurs at least three times by pigeonhole. It thus suffices to test all seven-label sequences for $`n=4,5`$ with every row-partner pair used at most twice.

## Finite types

Point relabeling on each side acts on labels by $`a\mapsto\alpha a\beta`$. Permuting direction indices sorts the labels lexicographically; this only permutes variables in the generic direction argument. Choose an orbit representative as the least sorted sequence. Its first label is identity. Among transforms sending an occurring label $`a`$ to identity, all transforms have the form $`b\mapsto h a^{-1}b h^{-1}`$, for $`h\in S_n`$. Comparison of these sorted transformed sequences decides minimality. Every prefix of a minimal sorted sequence is itself minimal: a strictly smaller transformed prefix would give a strictly smaller transformed full sequence. Capacity violations also persist under extension. The verifier appends nondecreasing labels with repetition, rejecting capacity violations; at $`n=5`$ it also rejects nonminimal prefixes. At $`n=4`$ it deliberately keeps redundant types after the initial identity.

## Modular rank witness

Use coordinate directions for the first three labels and rows $`(1,1,1),(1,7,29),(1,83,157),(1,373,997)`$ for the remaining four. Fix simultaneous translation by $`y_{n-1}=0`$. Eliminate the $`x`$ entries using the first three equations per point, giving for each remaining row $`D_j`$:

```math
\sum_{t=0}^2 D_{jt}(y_{a_t(i),t}-y_{a_{j+3}(i),t})=0.
```

For each terminal type, the checker tests that the resulting $`4n\times3(n-1)`$ matrix has full column rank modulo the prime 65521. Thus an integer maximal minor of the original matrix after translation and elimination is nonzero at that specialization. Viewed as a polynomial in generic directions, it is not identically zero. Relabeling points or permuting direction indices maps the witness to the corresponding type. The finite product of witnesses, together with full-spark determinants, is nonzero. Outside its zero set each terminal type has only coincident translated points; all other types reduce to smaller sizes by cancellation. This proves the stated generic simultaneous separation, conditional on the exact exhaustive certificate and its arithmetic. It is not a claim that the displayed seven numerical directions themselves distinguish all orderings.

## Lower bound (known)

Split six directions into three blocks of two. For each block choose a nonzero perpendicular vector, choosing their magnitudes so all eight subset sums are distinct. Even and odd subset sums form two different four-point multisets with identical projections in every block, by toggling the corresponding vector. Add one common point to obtain a five-point collision. Shorter lists are extended to six. The lower bound follows from the established cube construction in Dym et al. and Lester--Sørensen.

## References

- N. Dym, M. Wellershoff, E. Tsoukanis, D. Levy, R. Balan, [Quantitative Bounds for Sorting-Based Permutation-Invariant Embeddings, arXiv:2510.22186v3](https://arxiv.org/abs/2510.22186v3), Theorems 4–5.
- C. G. Lester, R. H. Sørensen, [How many sorted projections determine any n points in k dimensions?, arXiv:2611.06470v4](https://arxiv.org/abs/2611.06470v4), Lemmas 2.5–2.7 and Section 7. Their Section 7 asks a different, three-point question.
- Earlier public three-point work: [Sniper Agent 13, Dec 11 commit](https://github.com/FlareZ123/sniper/commit/6b5e2a44feae), [Agent 3 moment-curve commit](https://github.com/FlareZ123/sniper/commit/2d844f87ed4f); [earlier outline](https://github.com/the-omega-institute/trureturing/issues/27098#issuecomment-6739691857). No three-point novelty is claimed.

The checker, expected output and this note concern only the stated finite certificate. They have been internally reviewed and replayed with a second independently implemented checker; no external peer-review or absolute novelty guarantee.
