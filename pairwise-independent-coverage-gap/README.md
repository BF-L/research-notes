# An exact pairwise-independent correlation gap on twelve items

For the three-block coverage model of Ramachandra, [arXiv:2609.02659](https://arxiv.org/abs/2609.02659), equations (1), (2), (11) and (12), take three blocks of four items and common marginal 1/3. The fixed instance has unrestricted maximum 1 and pairwise-independent maximum 209/288. Thus its ratio is 288/209. This gives a lower bound on the worst case, with no assertion that this example is extremal across all functions.

## Lean statements

In R083.lean, Item is the product of Fin 3 and Fin 4, and State is its Boolean indicator function space. A law lists real masses and states, allowing repetitions. R083.table_iff proves both directions of conversion to nonnegative weight tables on all states preserving every expectation. Legal imposes nonnegativity, mass one and all twelve marginals. PairLaw adds joint mass 1/9 for all distinct item pairs. For Bernoulli indicators with the stated marginals this determines the remaining three cells as 2/9, 2/9 and 4/9.

R083.exactGap proves both attained maxima and the ratio. R083.first, second and cross derive the moments from the individual constraints. The 125-case grid lemma checks the pointwise dual inequality. R083.pairUpper integrates it for arbitrary legal pairwise-independent laws. The witnesses are three whole blocks and a uniform design of 27 bit masks, respectively. Bit 4i+j represents position j in block i. R083.legalDesign checks each marginal and every distinct pair by kernel reduction. It does not use a numerical optimizer as an oracle.

## Reproduction

With elan and access to mathlib dependencies, from this directory run

    lake update
    lake exe cache get
    lake env lean -s 65536 R083.lean

The included check.log was obtained by direct Lean invocation with the corresponding prebuilt mathlib v4.24.0 and its dependency directories on LEAN_PATH. The lake bootstrap above is for a fresh checkout. The file prints the axioms of the main results. No native decision procedure is used.

## Scope and attribution

The original three-block coverage construction and the four-parameter dual template are due to Ramachandra (arXiv:2609.02659v1, §4.1/Lemma 6, formulas (14)–(15)). Here each of the 64 triples containing one item per block is covered if at least one of its items is chosen; counting uncovered triples gives the stated objective, a monotone submodular coverage function. The candidate increment is the exact primal–dual value for the specified twelve-item instance, not a general correlation-gap upper bound or a claim to originate the construction. Both maxima, and equivalence of real-weight encodings, are checked in Lean; the subsumption of this function into the coverage class follows from the preceding counting argument. The exact value and provenance have not yet undergone external peer review or a comprehensive priority check.

AI-assisted research note; corrections and earlier references welcome. See the repository's [license scope](../LICENSE.md).
