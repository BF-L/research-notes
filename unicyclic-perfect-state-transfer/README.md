# Prescribed vertex spectral supports for perfect state transfer on unicyclic graphs

**AI-assisted research note · December 31, 2026.** Candidate mathematical proofs, internally cross-checked but not peer-reviewed. Full Lean verification has not been completed. The original problem is [Xingkun Song, *Perfect state transfer on unicyclic graphs*, arXiv:2610.41572v1, Question 8.8](https://arxiv.org/pdf/2610.41572v1#page=39).

## Scope

For a finite simple connected unicyclic graph with adjacency matrix $A$, perfect state transfer from distinct vertices $a,b$ at a positive time $T$ means $e^{-iTA}e_a=\gamma e_b$ for some unit-modulus scalar $\gamma$.

We address the inverse problem of realizing a prescribed **vertex** eigenvalue support, not the whole graph's spectrum. The candidate results construct graphs whose specified opposite vertices of a four-cycle each have support

$$
\{0\}\cup\{\pm s\sqrt2:s\in S\}
$$

and whose minimum positive transfer time is $\pi/\sqrt2$, with phase $-1$. Here $S$ is a finite set of positive odd integers containing $1$.

| Candidate result | Exact scope | Proof (Chinese) |
| --- | --- | --- |
| Four-element layer | Every $S=\{1,u,v,w\}$ with $3\le u<v<w$ odd | [Proof with two finite regression examples](four-element-proof.zh.md) |
| Five-element layer | Every $S=\{1,r,u,v,w\}$ with $3\le r<u<v<w$ odd | [Uniform integer allocation and tree construction](five-element-proof.zh.md) |
| Six elements, fixed prefix | $S=\{1,3,5,7,9,w\}$, every odd $w\ge11$ | [Uniform proof and 128-case regression](six-element-nine-prefix.zh.md) |
| Six elements, another fixed prefix | $S=\{1,3,5,7,11,w\}$, $w\ge15$ and $w\equiv\pm3\pmod{18}$ | [Base case](six-element-eleven-prefix-base.zh.md) · [Increment proof](six-element-eleven-prefix-extension.zh.md) |

These results would close the four- and five-positive-frequency layers of Question 8.8, and give two specifically delimited six-frequency families. We do **not** claim a solution for arbitrary six-element or larger supports, a characterization of whole-graph spectra, or optimal graph order.

## Mathematical approach and attribution

The four-cycle structure and tree-root resolvent recursion, characterizations, finite inverse search, and three-frequency realization are due to Song: Theorems 1.1–1.2, Lemma 7.1, Theorem 7.2, Corollary 7.4, equations (7.1), (7.5), (7.8), and Remark 8.7 in the [original paper](https://arxiv.org/abs/2610.41572v1). This note uses that machinery throughout.

The candidate addition is to exhibit feasible integer allocations for the specified larger supports, proving that the inverse construction is nonempty. The key technique is grouping equal polynomial terms under explicit tree capacities, balancing residue and rounding losses, and controlling the number of groups. One fixed six-frequency family also uses a repeatable positive increment preserving the same internal-root template. Its step-size minimality claim applies only to the stated template, not all possible realizations.

The original source asks about all finite positive odd spectra containing $1$. A targeted literature search did not locate a direct solution covering the full four- or five-element layers or the above fixed six-element families. This does not establish global priority; corrections and relevant prior work are welcome.

## Reproducibility and verification status

The proof files include formulas, explicit tree construction rules, and where indicated, executable JavaScript regression checks. The small numerical examples in the four-element proof, 128 examples in the six-element prefix-nine proof, the prefix-eleven base construction, and the 432-step increment checker have been re-executed with the expected outputs. These finite checks complement the algebraic arguments; they do not verify the full universal statements by themselves, nor do they require materializing the potentially very large graphs.

Internal multi-route proof checks have been completed for the stated scopes. Independent human expert review and complete Lean formalization are still pending. No claim of priority, journal acceptance, or engineering practicality is made.

## License

The original proof notes and supporting material follow the repository's [license scope](../LICENSE.md). Third-party material is excluded. LBF is the maintainer; the work is AI-assisted.
