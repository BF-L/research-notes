# A lower bound for one-independent connectivity on the six-cycle

This note concerns the six-cycle case of the problem posed by Day, Falgas-Ravry and Hancock, [arXiv:1909.13771v2, Definition 1.1, Proposition 8.2 and Problem 11.20](https://arxiv.org/pdf/1909.13771v2). It is an AI-assisted research result, not a peer-reviewed publication. Prior-art checking has been limited; global priority is not asserted.

## Result

Let each edge of the six-cycle C6 be open with probability at least p. One-independence means that the **complete vectors** of open/closed edge indicators on any two edge sets with disjoint vertex supports are independent. It does not merely mean pairwise edge independence.

Write f(p) for the infimum over such laws of the probability that the open-edge spanning subgraph is connected. For every 3/4 ≤ p ≤ 19/25, the result proved here is

```text
f(p) > 691/2000 + (34/25)(p - 3/4).
```

In fact the finite-law argument proves the uniform non-strict lower bound with an additional +7/100000. In particular, f(3/4) > 691/2000 = 0.3455. The previously recorded bound 17/64 = 0.265625 is improved by this specific inequality.

The existing three adjacent-pair construction gives the upper bound 27/64 at p=3/4. That known comparison is not a Lean claim in this package. We do **not** determine the exact optimum, the full six-cycle curve, or the general problem for other graphs.

## Proof outline and machine model

Set q = 1-p, d = p-3/4, and let X_i be the indicator that edge i is closed. There are exactly 64 binary closed-edge states; their weights are arbitrary nonnegative **real** numbers summing to one. The Lean theorem enforces the complete-vector factorization of binary pattern probabilities on every two vertex-disjoint edge sets. Because these edge sets are disjoint, requiring one global pattern to factor covers arbitrary independent choices of the two local patterns.

The six-cycle is connected after deleting zero or one edge; deleting two distinct edges separates the nonempty vertex interval between those edges from its complement. This is proved in the graph module via the standard cut characterization of connectivity: every nonempty proper vertex subset must have an open crossing edge. The indicator F is therefore precisely the indicator that at most one edge is closed.

1. Normalize any marginals at most q to exactly q by adding closed edges independently one at a time. The transformation is a nonnegative probability mixture preserving the full-closed moment factorization needed for the proof and not increasing connectivity. The initial whole-vector independence implies this factorization.
2. Define N = sum X_i, A and D and O as the counts of distance 1, 2 and 3 unordered closed pairs, U as the count of fully closed alternating triples. T counts closed triples containing adjacent pairs with a vertex-disjoint additional edge; G counts consecutive closed triples, L counts such triples together with their vertex-disjoint fourth edge, R counts opposed adjacent closed pairs taken together. Put b=2T−A, g=4L−G. Two 64-state integer certificates are checked by the Lean kernel:
   - 2F ≥ 2−2(D+O)+4U+2b−g−6R.
   - 96F ≥ 96−62N+28(D+O)+6U−7b−6g+21A+40R.
3. Taking expectations gives, with a=E[A] and r=E[R], the bounds
   - E[F] ≥ 1−9q²+4q³−4da−3r.
   - E[F] ≥ 1−31q/8+21q²/8+q³/8+7a/32+5r/12.
4. Local distance-two independence bounds the difference between consecutive adjacent-pair probabilities. The three opposite-pair sums consequently have pairwise differences at most 3/8; an elementary variance bound and squares give 4r ≤ a²/3+3/32.
5. Separate a≤29/50 from a≥29/50. In the second branch, combination of the two expectation bounds with coefficients 5/41 and 36/41 eliminates r. This proves a uniform positive margin at least 7/100000. The infimum over the feasible (nonempty) set therefore satisfies the strict bound, without assuming compactness or attainment.

## Files and verification

- **R079.lean**: finite state certificates, moment derivation, variance bound, scalar split, and marginal normalization; `uniformLowerBound`, `strictInterval`.
- **R079Bridge.lean**: exact 64-state real probability-table model, full vector independence, and strict infimum; `tableInterval`, `infimumStrict`.
- **R079Graph.lean**: graph cut connectivity and equivalence to F, and main results `graphInfimumStrict`, `graphAtThreeQuarters`.
- **check.log**: actual successful compilation/audit logs for the three source modules; harmless linter warnings are retained.
- **lean-toolchain**, **lakefile.toml**: dependency version pinning. The actual verified environment was Lean 4.24.0 commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b and mathlib v4.24.0 commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
- **verify-with-cache.sh**: direct compiler verification script, using the same module order, thread count and memory limits as the verified run.
- **SHA256SUMS**: release-source and log hashes.

Every displayed `#print axioms` check reports only `propext, Classical.choice, Quot.sound`. The source contains no admitted proof, replacement axiom, or native-decide certificate. All 64-state integer checks use kernel decision procedures.

### Reproduction

In a fresh project using Lean 4.24.0 and the pinned mathlib version, run `lake update`, obtain mathlib's official cache with `lake exe cache get`, and run `lake build`. The package configuration targets all three modules. A fresh dependency download from this package has not been re-tested as a separate Lake checkout; actual verification used the official, pinned mathlib cache with explicit direct compiler commands.

For an already cached mathlib checkout, run:

```bash
bash verify-with-cache.sh /absolute/path/to/lean /absolute/path/to/mathlib
sha256sum -c SHA256SUMS
```

This directly compiles the three modules in dependency order and emits the axiom audit. The first argument is the Lean executable; the second is the mathlib root containing .lake/build/lib/lean and .lake/packages.

No external researcher has certified the result. Machine verification is not a novelty or significance guarantee.
