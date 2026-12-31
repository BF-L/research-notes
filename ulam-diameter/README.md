# A quartic sufficient length for the Ulam diametric theorem

This directory contains a Lean 4 proof of a size bound and its equality cases for families of permutations.

## Theorem

Let $1 \le d < n$ be integers. Write permutations of $n$ symbols as words. The Ulam distance between two words is the minimum number of **common labels** whose deletion from both words leaves identical orders. Equivalently, it is $n$ minus the length of a longest common subsequence.

Suppose $n > 500000d^4$ and every pair of members of a family $F$ has Ulam distance at most $d$. Then

$$
|F| \le (n)_d = n!/(n-d)!.
$$

Equality holds exactly when there is a fixed set of $d$ free labels and a prescribed order of the remaining labels such that $F$ consists of **all** permutations inducing that order. Such a family is called a cylinder.

The bound allows the empty family and does not require any pair to attain distance $d$. A cylinder of this size exists for every $1 \le d < n$. The sufficient length condition is used for the upper bound and classification.

## Lean entry points

- [Input.lean](Input.lean) defines words on `Fin n`, deletion (`cut`), `OrderOn`, `dist`, and the nonempty family structure `Input`.
- [Final.lean](Final.lean) proves `P007.threshold` for arbitrary finite families, including the empty family. Its equality clause quantifies over all words. `P007.cylinder_realized` constructs the family for a given legal center. `P007.maximum_attained` supplies an admissible family of size `n.descFactorial d` without the length threshold.
- The file names and namespaces are retained for compatibility. The proof uses a recursive cover for large lifted-ball cost and separate counts at small cost. The two final statements have no additional covering or counting hypotheses.

## Mathematical context

Devlin and Douhovnikoff posed the [diametric problem for permutations in the Ulam metric](https://arxiv.org/abs/2403.02276). Sun, Zhao and Ge developed the lifted-ball approach in [The Ulam diametric problem for permutations: structure, exact bounds, and stability](https://arxiv.org/abs/2612.40620v1). See their Theorems 1.1–1.2 for the earlier sufficient length, Lemma 2.3 for the small witness argument, and Section 6, second open problem, for the threshold question.

The public abstract of [Diameter-two families of permutations in the Ulam metric: a linear bound outside cylinders and balls](https://doi.org/10.5281/zenodo.25653226), Transoperability No. 1396, v1.0.1, reports an earlier threshold refinement. The [updated public abstract (v1.0.4)](https://doi.org/10.5281/zenodo.25737799) likewise reports a threshold refinement, but its full general formula and the cited Fathi preprint were not independently verified here. This proof supplies a sufficient quartic bound. For sufficiently large $d$, it improves the explicit sufficient length given by Sun, Zhao and Ge in equation (4.2), whose threshold is at least $2^d\,4d(d+1)$. The maximum-size formula and equality classification themselves are already known under their sufficient-length hypothesis. We make no claim of priority, first polynomial bound, optimal constants or exponent, or numerical improvement at every $d$. The result leaves shorter lengths open in general. No comparison with unverified work is asserted.

## Reproduction

Use Lean 4.24.0 (commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and an already built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) at commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The included `lake-manifest.json` records that checkout's dependencies. The replay uses Bash, Git, GNU core utilities and the existing Mathlib cache. It does not download dependencies.

With the matching Lean executable on PATH, set MATHLIB to the absolute location of the built checkout. For example, if the checkout is in a sibling directory named mathlib, run from this directory

```bash
export MATHLIB="$(cd ../mathlib && pwd)"
sha256sum -c CONTENTS.sha256
bash replay.sh
```

The script checks the source manifest and compiles all 12 project modules in a fresh temporary output directory. [build.log](build.log) records a successful replay including the unused simp argument warnings. Both final declarations report only `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`. Lean checks the formal statements. This AI-assisted formalization carries no claim of external peer review.
