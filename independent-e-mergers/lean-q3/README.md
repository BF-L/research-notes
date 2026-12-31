# Increasing independent e-mergers — minimal Q3 verification

2026-12-31. AI-assisted formal proof supplement to the candidate manuscript, released for independent checking. LBF is the repository maintainer; no claim of peer review or global priority is made.

## What is proved

The original question is Vovk–Wang (Electronic Journal of Statistics, 2024), Section 7, Question 3, DOI 10.1214/24-EJS2228. The original [paper](https://www.math.uwaterloo.ca/~wang/papers/2024Vovk-Wang-EJS.pdf), Example 3, equation (22), gives the generalized martingale merger family for two inputs. The question asks whether increasing independent e-merging functions are always dominated by generalized martingale merging functions. To answer that universal claim negatively, two inputs suffice.

The main machine-checked result is **`Q3Counterexample.Q3_negative_K2_universal_final`**, near the end of Q3Counterexample.lean. It exhibits one explicit function F0 for all probability spaces (universe-polymorphic), Borel measurable, nonnegative on the nonnegative orthant, nondecreasing separately in each argument on that orthant, and taking arbitrary independent measurable nonnegative integrable e-values to an integrable nonnegative measurable e-value with expectation at most one. It is not pointwise dominated by any member of the family (22), even allowing arbitrary real strategy parameters and arbitrary real stake functions.

This is the minimal negative answer to Q3, not a claim that every stronger theorem in the earlier manuscript has been formally proved.

## Correspondence checklist

- Input e-value: measurable, nonnegative almost everywhere, expectation at most 1. The Lean representation uses real-valued integrable random variables; finite a.s. nonnegative e-values with finite expectation admit this representation. The original nonnegative extended-real formulation, if used, needs the usual a.s.-finite representative convention.
- Independence: Mathlib's `IndepFun X Y μ`; arbitrary probability space with `IsProbabilityMeasure μ`.
- Increasing: nondecreasing coordinatewise, matching the paper's non-strict meaning.
- Generalized martingale merger for two inputs: Eq. (22) consists of a mixture of the two reading orders, first stake constant and second stake an arbitrary function of first observation. The Lean function `merger22` implements exactly this structure. All legal choices are a subset of the real parameters/functions quantified over by the theorem.
- Domination: on all nonnegative real inputs. The weighted finite witness disproves such pointwise domination; it does not assume the comparator itself is an independent distribution.
- Stronger randomized-mixture result `F0_not_dominated_by_mixture` also verifies the integration of randomized two-step strategies under stated measurability and admissibility conditions.

## Proof map

1. IncreasingMergers.lean: finite exact arithmetic certificates.
2. BettingWitness.lean: weighted expectation of any two-order adaptive strategy is exactly its initial capital times 19 under an unnormalized dependent witness.
3. GridValidity.lean: explicit convex decomposition of grid marginal distributions; arbitrary real submean grid laws meet the payoff bound, not merely sampled pairs.
4. ContinuousGrid.lean: capped bilinear interpolation, monotonicity, nonnegativity and strict witness gap.
5. ProbabilityGrid.lean: measurable partition weights, integrability, independence factorization, marginal mean bound and universal continuous validity.
6. Q3Counterexample.lean: strategy mixture, Eq. (22), Borel measurability, and the final fixed-witness existential theorem.

The grid is {0, 1/2, 3/2, 2}. The witness weight mass is 19; F0 has strictly larger weighted sum than 19, while every Eq. (22) strategy has sum exactly 19. The grid probabilities used to prove validity are independent; the dependent witness used to separate the strategies is not asserted to be an independent input law.

## Replay

Install Lean 4.19.0 and prepare mathlib at its v4.19.0 commit c44e0c8ee63ca166450922a373c7409c5d26b00b. Run `lake exe cache get` from the mathlib checkout. From this package directory:

```bash
MATHLIB_DIR=/absolute/path/to/mathlib ./verify.sh
```

The script compiles every module in dependency order and scans the reported axioms. It exits on compiler error or sorryAx. The expected axioms are Lean's foundational propext, Classical.choice, Quot.sound only (some finite arithmetic lemmas require fewer). This is a six-module direct Lean build, not a claim of an independent Lake package build. Included replay logs record actual toolchain, compile outputs and axiom checks.

## Remaining work

The stronger proposed results for arbitrary K, strict coordinatewise monotonicity, and analytic/entire smoothing are not certified by this package. Originality, exact correspondence with the published paper, and prose clarity require independent human review. Any external publication should mark these limits.

## Recorded results

Both clean passes compiled all 6 modules, 55 axiom reports per pass, zero compiler errors and zero sorryAx. Only foundational axioms were reported, with two non-blocking unused-section-variable warnings. The final theorem Q3_negative_K2_universal_final appears in both logs.
