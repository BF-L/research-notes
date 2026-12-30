# Increasing subsequences in a uniform permutation · Lean 4

Full verification update, 30 December 2026. This directory formalizes the two threshold equivalences in the [research note](../README.md). The earlier nine-module bundle is retained in the Git history at [commit 0247302](https://github.com/BF-L/research-notes/commit/0247302a84889039519159728c3630e033c4628b). The new continuation discharges the two Pinsky moment inputs in Lean rather than leaving them as assumptions.

## What is checked

Start with [FullMomentThreshold.lean](FullMomentThreshold.lean) and the actual [statement inspection](statement-inspection.log).

For any sequence of natural numbers `K` that satisfies `0 < K n ∧ K n ≤ n` eventually, the four theorems below assume only that eventual admissibility condition:

* `R73.smallMoment` proves the small-window normalized second-moment condition.
* `R73.windowMoment` proves the uniform second-moment bound on every bounded window.
* `R73.weak_iff` establishes convergence in probability of the normalized number of increasing subsequences to one if and only if $k_n=o(n^{2/5})$.
* `R73.zero_iff` establishes convergence in probability of the normalized count to zero if and only if $k_n/n^{2/5}\to\infty$.

The convergence in [Public.lean](Public.lean) is defined on the original uniform permutation model, using the actual expectation and exponent $2/5$. `SmallMoment`, `WindowMoment`, `GroupedOverlapBound` and `CanonicalInterlaceBound` are not external hypotheses of the final four theorems. The fifth inspected theorem, `R73.canonical_interlace_bound`, supplies the canonical interlacing inequality.

## Proof map and mathematical attribution

- `R73Sort`, `Band`, `Distance`, `AnalysisBounds`, `Tail`, `Bridge`, and `Threshold` formalize the sorting law, permutation band estimates and threshold necessity/separation.
- The remaining combinatorial and analytic modules establish the interlacing bounds, normalized overlap envelope, and moment estimates. [FullMomentThreshold.lean](FullMomentThreshold.lean) joins both parts.
- The small-scale sufficiency and bounded-window second-moment estimate are due to R. G. Pinsky, [Law of large numbers for increasing subsequences of random permutations](https://arxiv.org/abs/math/0407353v2), Theorem 1(i)–(ii) and Proposition 2. The code re-proves a sufficient upper estimate by finite gap-weight and largest-block arguments; it does not recreate every lower bound or every part of Pinsky's result. The final checked overlap bound in `EnvelopeBridgeProgress.lean` uses constant 10 under its stated hypotheses.
- The exact matching condition is discussed by Ottolini–Starr 2026, [arXiv:2605.25274v3, p. 5](https://arxiv.org/pdf/2605.25274v3#page=5).

## Reproduce

This package uses Lean 4.19.0 (`6caaee842e94`) and mathlib4 v4.19.0, pinned commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The source archive contains no compiled dependency binaries. Install [elan](https://github.com/leanprover/elan) and Git, then on Linux run from this directory:

```bash
elan toolchain install leanprover/lean4:v4.19.0
export MATHLIB="$(mktemp -d)/mathlib4"
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git "$MATHLIB"
MODULES="$(cat mathlib-modules.txt)"
(cd "$MATHLIB" && lake exe cache get $MODULES)
MATHLIB="$MATHLIB" bash verify-local-lake.sh
```

The exact checkout, toolchain and source manifest are checked. The local-cache-oriented script links the cached dependency artifacts into the package without changing the dependency checkout, runs `lake build`, and checks the final statements and axiom reports. A bare `lake build` in an unprepared directory will not locate Mathlib. An equivalent entry point is `bash verify.sh` with `MATHLIB` already set.

On Windows the included `verify-direct.ps1` provides a direct compiler adapter after fetching the same pinned Mathlib modules. Example (substitute the local paths):

```powershell
powershell -ExecutionPolicy Bypass -File .\verify-direct.ps1 -Mathlib C:\path\to\mathlib -LeanBin C:\path\to\lean-4.19.0-windows\bin
```

The full new Windows adapter has not been freshly tested on the user's device; the successful integrated and independent clean replays below were performed in Linux.

## Verification evidence

- [SOURCE-SHA256.txt](SOURCE-SHA256.txt): all 38 source/configuration entries matched.
- [lake-build.log](lake-build.log): full build exit 0, 34 proof modules, 186 axiom reports.
- [exact-archive-replay.log](exact-archive-replay.log) and [independent-clean-rebuild.log](independent-clean-rebuild.log): two clean replays of the same source and script bytes, each full build successful with 186 build axiom reports and five additional final statement axiom reports.
- [statement-inspection.log](statement-inspection.log): the exported statements and their axiom dependencies.

No warnings, errors, `sorryAx`, or additional axioms appeared in the recorded runs. Standard dependencies are `propext`, `Classical.choice` and `Quot.sound`. The older [verification.log](verification.log) is historical evidence for the nine-module release, not the full proof. The Lean kernel checks these exact formal statements; it does not establish historical priority or constitute external peer review.

## Provenance and license

ChatGPT/Codex generated and revised the Lean implementation, ran the compiler and checked the reported axiom lists. Original code is offered under the [MIT License](LICENSE). Original documentation is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0), where rights exist and to the extent the licensor can grant them. Third-party works and mathematical facts are excluded; see [repository license scope](../../LICENSE.md).
