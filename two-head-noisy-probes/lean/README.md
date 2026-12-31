# Partial Lean verification

Actual replay in a cloud computer on 2026-12-31 with Lean 4.19.0 (commit 6caaee842e94) and mathlib v4.19.0 (commit c44e0c8ee63ca166450922a373c7409c5d26b00b).

Five independent Lean files compiled with exit code zero. Ten public theorem axiom reports list only propext, Classical.choice, and Quot.sound. No sorry or custom axioms. D2's initial attempt failed because three definitions over the real field needed the noncomputable modifier; the fixed file recompiled successfully. Its initial error log is retained.

| File | Verified statement(s) |
|---|---|
| D5.lean | avoidTwoRoots |
| D2.lean | responseFlip, gapFlip |
| PairLoss.lean | pairLossAt, pairedRiskBound |
| Algebra.lean | clearedPerturbation, lagrangeMinusOne, rationalNumerator, midpointNoise |
| ExponentVertices.lean | exponentVertices |

The full mathematical statement in the parent note is not formalized. In particular, the posterior measure, continuous partition coverage, and minimax inequalities have not been checked by the kernel. PairLoss.pairedRiskBound uses an already-integrated inequality as its hypothesis; it does not establish that hypothesis.

## Replay

Use the pinned toolchain and a prebuilt mathlib v4.19.0 source checkout. Set LEAN_BIN and MATHLIB to absolute paths to the Lean binary directory and mathlib checkout. Run bash check.sh. This verifies the source checksums and each exact file, prints its logs and checks the reported axiom sets. Rebuilding mathlib and package cache is a separate prerequisite. Node.js is only required for the parent exact arithmetic check, not Lean.

Version and compilation logs in this folder are from the actual replay. The independent outputs are retained as text, rather than distributing platform-specific .olean binaries.
