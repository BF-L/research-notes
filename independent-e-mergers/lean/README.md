# Partial Lean verification

Lean 4.19.0 (6caaee842e94), mathlib v4.19.0 (c44e0c8ee63ca166450922a373c7409c5d26b00b). Actual cloud compilation on 31 December 2026: three source files, two runs each, all exit 0, 15 theorem axiom reports per complete run. The outputs are the retained successful replay logs; reports contain only foundational Lean axioms, no sorryAx or custom axioms.

- IncreasingMergers.lean: exact mass, row/column means and payoff gap, parity contradiction and failure-mass inequality (8).
- GridValidity.lean: real grid marginal decomposition, positive balance, linear payoff validity, and sharp two-input bonus upper bound (4).
- BettingWitness.lean: both possible adaptive two-step reading orders, fair expectation and upper bound (3).

This **does not certify the full theorem**. In particular, the general-K dependent-law construction, integration over arbitrary independent real inputs, interpolation and mean completion, arbitrary probability mixtures of strategies, Poisson smoothing, and full quantifier correspondence remain to be formalized.

To reproduce: install Lean 4.19.0, obtain a prebuilt checkout of mathlib at the exact commit above, run `sha256sum -c SHA256SUMS`, then `bash check.sh /absolute/path/to/mathlib` with the correct Lean/lake on PATH. No network activity or external service is part of the underlying proof.
