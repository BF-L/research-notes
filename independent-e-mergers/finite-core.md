# Increasing independent e-mergers — finite core verification addendum

AI-assisted candidate research note, 31 December 2026. This supplements the original manuscript `Increasing-mergers.tex`, not a claim of complete mechanization.

## Explicit convex decomposition

For a probability law p=(a,b,c,d) on G={0,1/2,3/2,2}, mean one is equivalent to 2a+b=c+2d=:t. The four two-atom mean-one laws, in order, are
(1/3,0,2/3,0), (1/2,0,0,1/2), (0,1/2,1/2,0), (0,2/3,0,1/3).
The mixture coefficients before normalization are u=3ac, v=4ad, w=2bc, z=3bd. Their sum is t by mass and balance. Also t>0 since 2t=1+a+d. The corresponding mixture of vectors equals t p coordinatewise, by balance. Thus the four explicit laws span the full feasible probability polytope by convex mixture, not merely a rational grid sample. This supplies a constructive proof of the extreme marginal reduction in section 3.

For two inputs, the bonus is the zero-one matrix with rows [1,0,0,1], [0,1,1,0], [0,1,0,1], [1,0,1,0]. Its expectation on the four extreme laws on each side is exactly the table

| |1|2|3|4|
|---|---|---|---|---|
|1|1/9|2/3|1/3|7/9|
|2|2/3|3/4|1/4|1/6|
|3|1/3|1/4|3/4|5/6|
|4|7/9|1/6|5/6|4/9|

Hence for ALL (including irrational) independent grid laws with mean one the bonus expectation is at most 5/6. Equality occurs at pair (3,4). The previously stated weaker 8/9 suffices for the manuscript's all-K theorem; no change to the headline theorem or its normalization is needed.

`GridValidity.lean` proves the decomposition, positive denominator, arbitrary linear payoff bound and universal two-input real-marginal certificate (not a sample enumeration).

## Adaptive betting witness

On the same grid the unnormalized Q-weight matrix is [[1,0,0,1],[0,4,4,0],[0,4,0,2],[1,0,2,0]], with mass 19. For initial capital C, first stake s and completely arbitrary second stake function b, terminal capital when reading x first is C(1+s(x-1))(1+b(x)(y-1)). `BettingWitness.lean` proves that the weighted sum is exactly 19C for either reading order, and is at most 19 when C≤1. This covers every deterministic two-step strategy including arbitrary real-valued adaptive stakes. An arbitrary probability mixture satisfies the expectation bound by finite sums and integration; the integration step is not yet formalized.

## Remaining formalization
The original paper's section 2 all-K adaptive strategy argument; general K parity law normalization and conditional mass; product-bound lifting; arbitrary real-valued e-variable rounding and mean correction; analytic Poisson smoothing (validity, strictness and entire extension); final pointwise gap and section 5 remain prose proofs, not certified Lean theorems. The finite core has been checked; the full theorem remains unformalized. Original question: Vovk–Wang (EJS 2024), section 7 Q3, DOI 10.1214/24-EJS2228. Prior-art search does not guarantee novelty.

Replay: Lean 4.19.0 with mathlib v4.19.0 commit c44e0c8ee63ca166450922a373c7409c5d26b00b. Run `lake env lean /absolute/path/FILE.lean` from that mathlib checkout, for each of the three files. All source axioms must remain restricted to Lean foundational axioms only; inspect exit codes.
