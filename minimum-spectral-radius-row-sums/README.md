# Minimum spectral radius at prescribed row sums

## Statement and formal scope

Take a nonempty finite index set `Fin n` and nonnegative real row sums in nondecreasing order. Ties, zero rows and the all-zero case are included. For unsorted data, simultaneously permute the rows and columns first. The Lean statements take the sorted order as a hypothesis. The set `K d n` contains all real symmetric entrywise nonnegative matrices with those row sums. Diagonal entries are allowed and count once in the row sum.

Let D be the total row sum. Subdivide [0,D] into consecutive intervals of lengths dᵢ. The entry Tᵢⱼ of `mirror35 d n` is the length of the intersection of interval i with the reflection of interval j about D/2. Write λ for the maximum of xᵀTx over nonnegative nondecreasing real unit vectors x. In Lean this is `sSup (cone35 d n)`.

In namespace `Reflected.Saddle`, `SpectralEndpoint.lean` uses the following exact definition.

```lean
def stdFormula35 (A : M n) : ℝ≥0∞ := ⨆ t ∈ spectrum ℂ (cmat A), (‖t‖₊ : ℝ≥0∞)
```

Here `cmat` embeds the entries into the complex numbers. The expression takes the supremum of the moduli of all complex spectral values.

- `mirrorAll35` proves attainment of both the minimum of the real-valued radius and the maximum on the ordered cone.
- `standardValue35` proves `IsLeast (stdFormula35 '' K d n) (ENNReal.ofReal (sSup (cone35 d n)))`.
- `standardClass35` fixes **any** maximizing vector x as above. For **every** feasible A, the displayed minimum is attained by A if and only if Ax = λx. The same x tests all feasible matrices. No claim is made that T itself minimizes spectral radius.

The definition agrees by source inspection with the right side of mathlib v4.24.0, Mathlib/Analysis/Normed/Algebra/Spectrum.lean, lines 48–50 (source SHA256 4765e662206f4cfed135ca280e16fa6ebaa2cb76066fdfca50e2fdd561d9199b). The build uses mathlib's `spectrum ℂ` directly. The named constant `spectralRadius` was not imported or separately checked. Its module and eight direct imports were absent from the compiled cache used here. Their names appear in missing-wrapper.txt.

## Rebuild

Use Linux, Bash, GNU coreutils, Lean 4.24.0 (797c613eb9b6d4ec95db23e3e00af9ac6657f24b), and a prebuilt mathlib v4.24.0 tree with its Lake dependencies. The package contains no library binaries. The toolchain file and Lake dependency manifest are checked byte for byte. The build environment lacked Git metadata for mathlib itself, so no independent assertion about its checkout commit is made.

```bash
sha256sum -c CONTENTS.sha256
export PATH=/absolute/path/to/lean-4.24.0-linux/bin:$PATH
bash build.sh /absolute/path/to/mathlib > replay.log 2>&1
tail -30 replay.log
```

Run from the extracted directory. The script checks SOURCES.sha256, creates a fresh temporary directory, copies the eight Lean files, resets LEAN_PATH and builds in this order.

| File | Role |
|---|---|
| Reflected.lean | Reflection transport and ordered cost |
| Saddle.lean | Feasibility, concavity and optimal pairing given minimax |
| Minimax34.lean | Proof of the minimax input via finite separation and compactness |
| EveryPair21.lean | Exchange and ordering for positive degrees |
| Value35.lean | Positive-degree variational equality |
| Spectral35.lean | Complex spectrum and eigenvector bounds |
| SpectralEndpoint.lean | Nonnegative degrees, optimum and all minimizers |
| Audit.lean | Definition, statement and axiom checks |

The preserved clean build in build.log had eight successful exits and four linter warnings. Only its randomly generated temporary path was replaced by <BUILD_DIR>. The Lean files and build script match the compiled inputs byte for byte. axioms.txt records all 57 axiom reports including repeats. The endpoints use only propext, Classical.choice and Quot.sound. CONTENTS.sha256 covers every other file in this package.

## Context and status

This AI-assisted note addresses the weighted-matrix part of the general-degree-sequence question in [Ben-Shimon, Eisner and Hoory, §8, question 2, arXiv:2607.17895v1](https://arxiv.org/html/2607.17895v1#S8). Their Theorem 1.4 treats two distinct degrees. The proof combines classical finite-dimensional minimax/separation and countermonotone transport (see, e.g., [Puccetti and Wang, *Extremal dependence concepts*, 2015](https://sas.uwaterloo.ca/~wang/papers/2015Puccetti-Wang-STS.pdf)). The result is restricted to the weighted model permitting diagonal entries; it does not resolve Hong's conjecture for simple graphs. See [the mathematical proof](PROOF.md).

The complete ordered-degree theorem and all-minimizer characterization are Lean-checked for the explicit complex-spectrum expression stated above. The statement and source were independently reviewed, and the final module independently recompiled. The eight-module clean build is preserved. A limited literature search did not find the same combined formula and equality characterization; global priority is not certified. This is not a peer-reviewed publication. Corrections and references to earlier work are welcome. See [license scope](LICENSE.md).

## Supplement: candidate optimality certificate

The [residual certificate](residual-certificate/) provides a separate machine-checked necessary and sufficient condition for a supplied strictly positive nondecreasing candidate to maximize the Rayleigh quotient over the nonnegative monotone cone. This is a technical complement to the variational formula above, not a new general optimization principle or a candidate-search algorithm. It uses established first-variation and weighted-square methods. Three project modules and an independent invocation were cleanly rebuilt with only the standard three axioms; see its own reproduction instructions and logs.
