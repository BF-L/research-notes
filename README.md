# Research Notes

AI-assisted mathematical research notes and reproducible computational experiments. Independent verification, corrections, and pointers to earlier work are welcome.

AI 辅助数学研究与可复现计算实验。欢迎独立核查、纠错及相关文献线索。

## Research index by field · 按领域分类

### Probability & statistics · 概率与统计

| Topic | Candidate result | Materials |
| --- | --- | --- |
| **Probability theory** | Sharp weak-law threshold for increasing subsequences of random permutations; complete supercritical separation | [R73 theorem and proof](increasing-subsequence-threshold/) |
| **Mathematical statistics** | Increasing independent e-mergers outside generalized martingale domination (candidate answer to Q3) | [All-K strong theorem and full Lean verification](independent-e-mergers/) |
| **Probability / percolation** | Strict lower bound on one-independent six-cycle connectivity; for p=3/4, >0.3455 | [G11 theorem and full Lean proof](one-independent-six-cycle/) |

### Quantum information & spectral graph theory · 量子信息与谱图论

| Topic | Candidate result | Materials |
| --- | --- | --- |
| **Quantum walks / spectral graph theory** | Candidate unicyclic PST inverse constructions for all four- and five-frequency layers and two specified six-frequency families | [Proof notes and regression checks](unicyclic-perfect-state-transfer/) |
| **Quantum graph theory** | Candidate exact quantum chromatic number of ternary Hamming graphs at the critical distance (all admissible lengths) | [Proof and regression check](ternary-hamming-quantum-coloring/) |

### Combinatorics & discrete geometry · 组合与离散几何

| Topic | Candidate result | Materials |
| --- | --- | --- |
| **Algebraic combinatorics** | Dowling geometries: a sign-free counting rule (the authors reported an earlier independent solution) | [Project](dowling-ikl/) · [PDF](dowling-ikl/Dowling-IKL.pdf) · [Check](dowling-ikl/verify.py) |
| **Discrete geometry** | Sorted projections of four and five points: candidate exact generic direction bounds | [Project](sorted-projections-45/) · [PDF](sorted-projections-45/proof.pdf) · [Check](sorted-projections-45/check.cpp) |
| **Graph theory** | Triangle-free rectangle intersection graph requiring six colors, using 3,598 rectangles | [Project](rectangle-coloring/) · [Note](rectangle-coloring/NOTE.md) · [Check](rectangle-coloring/check.py) |
| **Combinatorial optimization / submodularity** | Exact pairwise-independent gap 288/209 for a specified 12-item coverage instance | [G10 proof, Lean source and checks](pairwise-independent-coverage-gap/) |
| **Finite geometry / combinatorics** | Upper bound 21 for the maximum permutation cap size modulo 26 (earlier bounds 18–24) | [G14 updated proof and full Lean certificate](permutation-caps-mod26/v21/) |
| **Extremal combinatorics / Ulam metric** | Explicit quartic sufficient threshold for the diametric theorem and its equality families | [G13 theorem and full Lean proof](ulam-diameter/) |

### Linear algebra & matrix theory · 线性代数与矩阵论

| Topic | Candidate result | Materials |
| --- | --- | --- |
| **Weighted spectral graph theory** | Variational formula and all minimizers of spectral radius for symmetric nonnegative matrices with prescribed row sums | [G15 proof and full Lean certificate](minimum-spectral-radius-row-sums/) |
| **Matrix theory** | A real doubly stochastic spectrum of order six with no symmetric nonnegative realization | [Project and proof](doubly-stochastic-spectrum-6/) · [Check](doubly-stochastic-spectrum-6/check_six.py) |

### AI & mathematical information · AI 与数学信息

| Topic | Candidate result | Materials |
| --- | --- | --- |
| **Mathematical information / idealized attention** | Noisy two-head response probing: matching static three/four and adaptive three query orders | [H2 candidate proof and partial Lean verification](two-head-noisy-probes/) |
| **Optimization / gradient descent** | Unique minimax sequence for a specified restricted three-step domain, attained worst-case score | [G12 theorem and full Lean proof](three-step-gradient-minimax/) |

Each project has its own README, supporting material, reproducibility instructions and license. The original rectangle project has moved into [rectangle-coloring](rectangle-coloring/); its [previous version](https://github.com/BF-L/research-notes/tree/f53e874e10dcf309a876cfa0ec09af0407e71e0f) remains available in the commit history.

## Research status

These are AI-assisted candidate results and certificates, not peer-reviewed publications. Computational tests supplement, rather than replace, the accompanying mathematical arguments. No claim of global priority or originality is made without external verification. Scope and attribution are given in each note.

## Reuse

Original code uses MIT; original documentation and project-generated data use CC BY 4.0, only to the extent the licensor can grant those rights. Third-party materials are excluded. See [license scope](LICENSE.md) and the project-specific licenses. LBF is the repository maintainer and licensor, not a claim of academic authorship.
