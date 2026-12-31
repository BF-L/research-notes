# Increasing mergers of independent e-values beyond generalized martingale mergers

**AI-assisted candidate research note, 31 December 2026.** The full mathematical argument is available in the [manuscript (PDF)](Increasing-mergers.pdf) and [LaTeX source](Increasing-mergers.tex). This is a working note released for independent checking, not a peer-reviewed publication. The stronger theorem for **every K ≥ 2** is now machine-checked in the [full Lean supplement](lean-all-k/). The earlier [two-input counterexample](lean-q3/) remains available as a historical checkpoint. The manuscript's original verification footer predates this new supplement. No claim of global priority is made. LBF is the repository maintainer.

## Problem and candidate result

Vladimir Vovk and Ruodu Wang, [*Merging sequential e-values via martingales*, Electronic Journal of Statistics 18 (2024), 1185–1205](https://doi.org/10.1214/24-EJS2228), [Section 7, Question 3, p. 1203](https://www.math.uwaterloo.ca/~wang/papers/2024Vovk-Wang-EJS.pdf#page=19), ask whether every nondecreasing independent e-merging function can be dominated pointwise by a generalized martingale merging function. Their Example 4 (credited to Zhenyuan Zhang) establishes failure of domination without monotonicity.

An e-variable is nonnegative and has expectation at most one. An independent e-merger is a Borel nonnegative function F of K inputs whose expectation is at most one whenever its inputs are independent e-variables.

**Theorem (formalized; see the correspondence notes).** For every integer K ≥ 2 there is a symmetric independent e-merger F, strictly increasing in each coordinate and extending to an entire function, such that

```math
0\le F(x)\le\frac{6K+1}{3K+8/9}<2,\qquad
\max_{z\in G^K}(F(z)-M(z))\ge\frac{1}{54K+16}
```

for every generalized martingale merger M of Vovk–Wang (18)–(19), where G={0,1/2,3/2,2}. Thus it gives a negative answer to Q3, even under stronger regularity conditions. The gap is a guaranteed separation, not asserted optimal.

## Proof idea (two-input finite core)

Use the dependent law Q on G² and the bonus matrix W indicating the support of Q:

```math
19Q=\begin{pmatrix}1&0&0&1\\0&4&4&0\\0&4&0&2\\1&0&2&0\end{pmatrix},\qquad
W=\begin{pmatrix}1&0&0&1\\0&1&1&0\\0&1&0&1\\1&0&1&0\end{pmatrix}.
```

Each row and each column of 19Q annihilates the centered grid vector (-2,-1,1,2). Therefore every adaptive betting strategy has expectation at most its initial unit capital under Q, and so does every probability mixture of such strategies.

For independent grid inputs with mean one, the bonus expectation is at most 5/6 (a sharpened two-input bound). An explicit convex decomposition into four two-point mean-one laws and an exact 4×4 certificate establish this for arbitrary real-valued probability masses, not just sampled rational masses. Define on the grid

```math
F_0(x,y)=\frac{3(x+y)+W(x,y)}{6+8/9}.
```

The linear term makes every adjacent grid slope positive, and the independent-input expectation bound gives validity after raising means to one. Under Q, the bonus is always one and both coordinate means are one, so the grid payoff has expectation 63/62 > 1. This separates it from all generalized martingale mergers. Q is used only as a separating law, not as an independent input law for validity.

The manuscript gives the general-K construction through a parity (CHSH-type) obstruction, extends the grid payoff by multilinear interpolation and capping, then uses Poisson smoothing to obtain strict increase and analyticity on the required continuous domain. The smoothing loss is bounded explicitly. The [full Lean development](lean-all-k/) proves the general-K construction, strict monotonicity, entire extension, independent-input validity and quantitative separation. The finite exponential-polynomial extension implements the capped Poisson average; the earlier nonsmooth and two-input proofs remain included.

## Verification and limits

- **[Complete main theorem for every K ≥ 2](lean-all-k/README.md).** The final theorem is [`allK_strong_Q3`](lean-all-k/StrongResult.lean). It establishes the stronger analytic and strict-monotonicity claims and the quantitative pointwise gap. [Precision.lean](lean-all-k/Precision.lean) and [PrecisionWitness.lean](lean-all-k/PrecisionWitness.lean) verify the finite conditional-mean obstruction and nonprecision consequence in the stated finite-label model.
- [Complete Lean proof of the minimal Q3 counterexample](lean-q3/README.md): six modules, two clean successful replays with 55 axiom reports each; no sorryAx, only foundational axioms. The main theorem is [`Q3_negative_K2_universal_final`](lean-q3/Q3Counterexample.lean), proving a single valid increasing independent e-merging function on arbitrary probability spaces that is not dominated by any generalized martingale merger in equation (22). See the original-question correspondence checklist and replay instructions.
- [Earlier finite-core verification](lean/README.md) is preserved for comparison. All-dimensional mechanization supersedes the partial status of those earlier files.
- [Explicit finite-core addendum](finite-core.md): constructive convex decomposition and exact two-input payoff certificate; [independent exact arithmetic checker](check.py).
- The bound F < 2 prevents rejection at conventional levels α ≤ 1/2 using a threshold 1/α. No practical power advantage, resolution of Q1/Q2/Q4, or journal acceptance is claimed.
- No global originality claim; a limited literature search found no direct matching result, and expert review is pending. Corrections and references are welcome.

AI systems contributed to mathematical development, checks, research and writing. Original source and documentation follow [license scope](../LICENSE.md), to the extent rights can be granted. Third-party papers and material are excluded.
