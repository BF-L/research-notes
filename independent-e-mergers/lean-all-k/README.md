# Increasing independent e-mergers: formal verification for every K ≥ 2

31 December 2026. AI-assisted research supplement for independent checking. The related candidate manuscript is [available in the project](../Increasing-mergers.pdf). LBF is the repository maintainer; no peer review, journal acceptance, or global priority is claimed.

## Final theorem

`P6AllK.allK_strong_Q3` in [StrongResult.lean](StrongResult.lean) proves, for every integer K ≥ 2, a **single symmetric, strictly coordinatewise increasing independent e-merging function** F on the nonnegative real K-orthant, with an entire extension to complex K-space. It returns nonnegative values bounded by (6K+1)/(3K+8/9) < 2. For every probability mixture M of legal real adaptive betting rules, there is an input in G^K, where G = {0, 1/2, 3/2, 2}, with

```math
F(z)-M(z) \ge \frac{1}{54K+16}.
```

This is the strengthened negative answer to Question 3 in Vovk and Wang, *Merging sequential e-values via martingales*, Electronic Journal of Statistics 18 (2024), pp. 1185–1205, [DOI 10.1214/24-EJS2228](https://doi.org/10.1214/24-EJS2228), §7 Q3. The finite adaptive decision tree corresponds to the rule family in §6 (18)–(19). The proof is for arbitrary independent measurable integrable, nonnegative almost everywhere real random variables of mean at most one, on arbitrary probability spaces, and arbitrary probability mixtures of legal real-reading trees whose initial capitals and terminal payoffs are measurable. The original finite-step reading rule chooses an unread index and pre-observation stake before each observation; a real decision tree exactly expresses this, permitting early stop as well. No independence is imposed on the separating law Q. Real-valued representatives are sufficient for nonnegative e-variables finite almost surely with finite expectation.

The complex extension is a finite exponential-polynomial expression, using the exact Poisson tail after the grid interpolant caps its inputs. Lean establishes `Differentiable ℂ` on the entire finite-dimensional complex space and equality with the real construction on the nonnegative orthant.

The Section 5 observation is proved in [Precision.lean](Precision.lean) as `P6AllK.Precision.precise_mixture_expectation_one` for finite labels with a separate centered-value function at each coordinate and strictly positive mean-one reference distributions. Arbitrary finite marginal supports can be represented on one common finite label space by duplicating labels for coordinates with fewer support points; distributing mass among duplicate labels preserves all conditional moment identities and the payoff. The concrete separating law is formally connected in [PrecisionWitness.lean](PrecisionWitness.lean), proving `P6AllK.chosenF_not_precise`. The relabeling observation is a correspondence explanation, not a separate machine-checked theorem for heterogeneous types. No affirmative result on Q4 or practical power improvement is claimed.

## Proof map

- **ParityFiber, ProductBound, GridProduct, GridPayoff**: original symmetric parity-support law, all-dimensional centered conditional moments, four-cell obstruction, the 8/9 independent grid bound, and mean correction.
- **DependentLaw, Separation, Adaptive, Mixture**: normalized dependent law, exact expected gap, adaptive finite decision-tree fairness, and arbitrary measurable probability mixtures.
- **ContinuousGrid, ContinuousAllK, ProbabilityGrid, ProbabilityAllK, RealStrategies**: capped multilinear interpolation, symmetry and monotonicity, arbitrary independent real inputs, and real strategy restriction. The intermediate theorem `P6AllK.allK_continuous_Q3` answers the original question without strictness or entire regularity.
- **LipschitzAllK**: exact 5/D Lipschitz bound in the ℓ¹ norm, D = 3K+8/9.
- **PoissonBasics, PoissonCap, SmoothLaw, SmoothingError**: exact Poisson mass, first and second factorial moments, variance, finite tail sums, monotone coupled expectation, strict increase, chosen smoothing scale 2(90K)^2, and the 1/(18D) approximation bound.
- **SmoothProbability, Entire, StrongResult**: smoothed ie-merger validity, entire extension, quantitative separation, and the combined theorem.
- **Precision, PoissonCorrespondence, PrecisionWitness**: the precise-merger obstruction, exact iterated capped Poisson averaging correspondence, and concrete nonprecision.

## Reproducibility

Lean 4.19.0, mathlib v4.19.0 at commit c44e0c8ee63ca166450922a373c7409c5d26b00b. Obtain the mathlib dependency cache using `lake exe cache get` in that checkout. Then:

```bash
MATHLIB_DIR=/absolute/path/to/mathlib ./verify-all.sh
```

The script compiles every module in dependency order; it exits on compiler errors or sorryAx. Source files and replay logs are included with a SHA256 manifest. No compiled binary, identity credential, or private research notes are included. The earlier K=2 and all-K nonsmooth proofs remain useful intermediate milestones; the manuscript's historical verification footer predates this full supplement.

AI systems contributed heavily to mathematical development, proof formalization, checks, research and writing. Independent human review remains necessary, especially for the correspondence to the published problem and earlier literature.

### Recorded replay results

The complete 25-module build ran cleanly and produced 302 axiom reports (`combined.log`). The initial 22-module main-theorem build ran cleanly twice with 282 reports each (`replay1.log`, `replay2.log`, identical). The three auxiliary modules were also replayed separately twice each (6, 6, and 8 reports respectively, matching outputs). All compiler exit statuses were zero; no sorryAx or custom axioms occurred. Only propext, Classical.choice and Quot.sound were reported, or subsets of these. Non-blocking compiler lint/deprecation warnings remain in the logs.
