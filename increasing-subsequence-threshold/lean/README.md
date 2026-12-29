# Increasing subsequences in a uniform permutation · Lean 4

This directory formalizes the two new directions of the [research note](../README.md) at [commit 1b82d48](https://github.com/BF-L/research-notes/blob/1b82d4862be2ad5cc7816b0024340ae006dc2215/increasing-subsequence-threshold/README.md). Start with [Public.lean](Public.lean).

## What is checked

Take any sequence of natural numbers `K` with `0 < K n ∧ K n ≤ n` eventually. Write $`k=K(n)`$ and $`s=k/n^{2/5}`$. The variable $`Z`$ counts increasing subsequences of length $`k`$ in a uniform permutation of $`n`$ elements. `NormalizedConvergence K c` means that for every positive $`ε`$, the probability of $`|Z/\mathbb E Z-c|\ge ε`$ tends to zero. The definition uses explicit finite sums and the actual expectation.

Two theorems use only the indicated sequence and convergence assumptions, with no external moment estimates.

* `R73.weak_necessary` proves that convergence in probability to 1 implies $`s\to0`$.
* `R73.supercritical_zero` proves that $`s\to\infty`$ implies convergence in probability to 0.

The two **conditional** equivalences take additional hypotheses defined in [Conditional.lean](Conditional.lean). Put $`L=Z/\mathbb E Z`$ and $`ρ=s^{5/2}`$.

* `R73.weak_iff_given_smallMoment` assumes `SmallMoment K`. If $`ρ\to0`$, then $`\mathbb E[(L-1)^2]\to0`$.
* `R73.zero_iff_given_windowMoment` assumes `WindowMoment K`. For every $`C>0`$ some $`M>0`$ eventually bounds $`\mathbb E[L^2]`$ at all indices with $`ρ\le C`$.

These inputs come from R. G. Pinsky, [*Law of large numbers for increasing subsequences of random permutations*](https://arxiv.org/abs/math/0407353v2), Theorem 1(i)–(ii). For the window statement, any failure would give a subsequence of bounded ratios with diverging second moments. Pass to a convergent subsequence of ratios and apply (i) at limit zero or (ii) at a positive limit. These literature estimates and their translation into the two hypotheses are **not** proved here. The hypotheses are arguments, never added axioms.

## Proof map

* `R73Sort` constructs the sorting law, likelihood ratio, expectation and total variation identities.
* `Band` proves the permutation variance formula and band estimates. `Distance` bounds sorting displacement using cuts.
* `AnalysisBounds` and `Tail` handle numerical estimates and limits.
* `Bridge` connects sorting to the band statistic. Its clipped test gives the public bound (6), $`1/(16+240n/k^{5/2})\le\mathrm{TV}`$ for $`n\ge k\ge400`$. This proof uses a different test estimate from the note.
* `Threshold` proves necessity and supercritical separation. `Conditional` and `Public` give the moment implications and the statements in the original normalization.

## Reproduce

Use Bash, Git and [elan](https://github.com/leanprover/elan) on Linux. From this directory, with Lean 4.19.0 and mathlib v4.19.0 pinned as below, run

```bash
elan toolchain install leanprover/lean4:v4.19.0
export MATHLIB="$(mktemp -d)/mathlib4"
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git "$MATHLIB"
(cd "$MATHLIB" && lake exe cache get)
bash verify.sh
```

An existing mathlib v4.19.0 checkout with compiled dependencies can be used by setting `MATHLIB` to its absolute path. The script compiles all nine files in a temporary directory, using only the specified dependency tree and the Lean distribution. It checks the axiom output for all four public statements. A successful run ends with `All nine modules checked.` See [verification.log](verification.log) for the recorded run. Standard Lean axioms are `propext`, `Classical.choice` and `Quot.sound`. Axiom output does not remove hypotheses in theorem statements.

### Lake build status (29 December 2026)

The released directory is a source bundle, not a standalone Lake package: it does not contain a `lakefile.lean` or `lakefile.toml`. Running `lake build` directly here therefore exits with a missing-configuration error. Use `bash verify.sh` for the reproducible verification described above.

As an additional check, all nine released Lean sources were copied byte-for-byte into an isolated Lake package with Lean 4.19.0 and mathlib v4.19.0 (the default build target included all nine modules). Running `lake build` there completed successfully with exit status 0 and 57 recorded axiom reports. No proof source was changed. This checks compilation, not the two external Pinsky moment estimates, which remain explicit hypotheses of the conditional theorems as described above.

## Provenance and license

ChatGPT/Codex generated and revised this Lean implementation, ran the compiler and checked the reported axiom lists. Kernel checking does not establish historical priority or constitute external peer review.

Original code in this folder is offered under the [MIT License](LICENSE). Original documentation is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), in each case where rights exist and to the extent the licensor can grant them. Third-party works and mathematical facts are excluded. See the [repository license scope](../../LICENSE.md).
