# Optimal noisy probes for a normalized two-head softmax response

**AI-assisted mathematical research note (H2), 31 December 2026.** Released for independent verification. LBF is the repository maintainer. The note treats an idealized scalar model, not the performance of a deployed language model. The six minimax orders below have internal mathematical reviews but not external peer review. Only the listed algebraic and finite components have been checked in Lean.

## 1. Model and statement

Let M ≥ 2. The unknown function has the form

```math
F(t)=w\frac{t}{t+s_1}+(1-w)\frac{t}{t+s_2},\quad
t>0,\quad 0<w<1,\quad M^{-1}\le s_1,s_2\le M.
```

The poles can coincide, and there is no positive lower bound on the two weights. With fixed query and two token types of multiplicities n₀,n₁, an individual head's mass on the second type is t/(t+s), where t=n₁/n₀ and s is the exponential of the difference in logits. Our probe model allows arbitrary positive real t, a mathematical relaxation of integer token multiplicity ratios. Only the scalar normalized mixture is considered, without positional encoding, other layers or a general output projection.

The algorithm knows M and ε>0. A query x yields F(x)+η, with |η|≤ε. A static algorithm chooses all probes before receiving any answers; an adaptive algorithm may use the previous answers. A randomized algorithm may also use a private random seed ξ. The adversary chooses one F and one entire vector of noise coordinates before the seed is drawn, not in response to it. Take measurable algorithms and losses. The loss is uniform over t>0, and the minimax risk is

```math
R=\inf_A\sup_{F,\eta\in[-\varepsilon,\varepsilon]^k}
\mathbb E_\xi\big[\sup_{t>0}|\widehat F_A(t)-F(t)|\big].
```

The expectation is trivial for deterministic algorithms. The target is the *function* rather than the possibly non-identifiable individual parameters.

**Candidate theorem (six cases).** The following orders hold with absolute comparison constants uniform in M and ε:

| Query design | Deterministic | Private randomized |
|---|---|---|
| Static, three | Θ(min(M³ε,1)) | Θ(min(M³ε,1)) |
| Static, four | Θ(min(M²ε,1)) | Θ(min(M²ε,1)) |
| Adaptive, three | Θ(min(Mε,1)) | Θ(min(Mε,1)) |

This note uses a single conservative lower constant for all cases; it does not optimize numerical constants. The proof of the upper bounds is deterministic, and the lower bounds use a fixed input distribution valid for randomized algorithms. In particular the same orders hold with either type of algorithm.

## 2. Upper bounds

For any two model functions the difference has the form

```math
F(t)-G(t)=\frac{tP(t)}{D(t)},\quad
D(t)=\prod_{j=1}^4(t+s_j),\qquad \deg P\le2.
```

This follows by cross multiplication, since both weights sum to one and the degree-three leading numerator terms cancel after the factor t is removed. Repeated poles cause no problem. With three distinct nodes x_i, quadratic Lagrange interpolation gives a bound by the maximum node discrepancy times the sum of three factors

```math
A_i(t)=\frac{t}{x_i}\prod_{j\ne i}\frac{|t-x_j|}{|x_i-x_j|}
\prod_{\ell=1}^4\frac{x_i+s_\ell}{t+s_\ell}.
```

An estimator can choose a response compatible with the observed data: the true response is compatible, so two compatible responses differ by at most 2ε at each node. Equivalently, one may output the pointwise midpoint of the infimum and supremum of compatible responses. These envelopes can be taken over the compact closure of the model (allowing weights 0 and 1), which contains the original model and satisfies all upper-bound inequalities; the resulting estimators can be taken measurable by compactness and the continuity of the response. A constant 1/2 estimator gives loss at most 1/2. The reciprocal transform F↦1−F(1/t) preserves the model and the uniform discrepancy.

### Static three

Use nodes 1/2,1,2. The reciprocal symmetry reduces the analysis to t≥1. For 1≤t≤2 the three factors are bounded by absolute constants: the node gaps are fixed and each factor (x+s)/(t+s) ≤2. For t≥2 every such ratio is at most (M+2)/(t+M). Each interpolation numerator is O(t²), the denominator is a fixed positive constant, and t/x is O(t). Consequently the sum is bounded by O(M⁴ t³/(t+M)⁴)=O(M³), since max over positive t of t³/(t+M)⁴ is 27/(256M).

### Static four

Put N=max(4,ceil(M)), so M≤N≤2M, and use 1/N,1/2,2,N. For t≥1 use the three nodes 1/2,2,N. For t≤1 apply reciprocal symmetry and the other triple. For 1≤t≤N, the first two interpolation factors are O(t²): the distance to the large node divided by the corresponding node gap is bounded, and each denominator ratio is bounded by 2. The third factor is O(N/t) because its Lagrange factor is O(t²/N²) and each ratio is at most N/t. These bounds are O(M²).

When t≥N, the sum of the first two factors is O((t³/N)(M/(t+M))⁴)=O(M³/N)=O(M²); the large-node factor is O((t³/N³)(N/t)⁴)=O(1). This proves the four-static upper order.

### Adaptive three

Write a=1/M, b=M; if ε>a/8 the constant estimator suffices. Otherwise first probe 1, clip the answer to [1/(1+b),1/(1+a)], call the clipped value m, and set h=(1−m)/m. If h>1, use the reciprocal transform, with h replaced by its reciprocal and subsequent actual probes inverted. We can thus assume a≤h≤1.

Every compatible model has odds at t=1 within a factor two of h: clipping cannot increase the error, and each of m and 1−m is at least 1/(1+M), whereas ε≤1/(8M). The true odds lies between the two poles, so each compatible model has at least one pole ≤2h and one ≥h/2. For two compatible models together there are at least two poles of each type.

Take the other nodes to be a and q=θMh² where θ∈{1,2,4} is selected so q is separated from both a and 1 by a ratio at least sqrt(2). Each of the two open forbidden intervals can exclude at most one of the three choices. Thus all actual node distances satisfy |x−y|≥max(x,y)/4.

For the continuous exponent estimate first take the ideal nodes a,1,Mh². Put H=log_M(h) ∈[-1,0], U=log_M(t), d=1+2H, and let X range over the three indexed node exponents -1,0,d. When a node x≥t, monotonicity in s of (x+s)/(t+s) lets us bound the four-pole ratio using poles (a,a,h,h) up to a factor 4; when x≤t use (h,h,b,b) up to the same factor. Replacing sums by maximum terms costs at most 2⁴. For each index i the ideal base-M exponent of the resulting maximum-expression bound is

```math
E_i=U-X_i+
\sum_{p\in\mathcal P_i}[\max(X_i,p)-\max(U,p)]
+\sum_{j\ne i}[\max(U,X_j)-\max(X_i,X_j)],
```

where P_i consists of (-1,-1,H,H) when X_i≥U, or (H,H,1,1) otherwise. The branch agrees at equality. The exponents are piecewise affine on the vertical strips H∈[-1,-1/2] and H∈[-1/2,0], partitioned in U by -1,H,0,d,1. The boundary lines do not cross within either strip, so the maximum on every bounded cell lies at a vertex. In the tails U<-1 and U>1, the slopes are respectively +1 and −1. Thus it suffices to check the following vertices (values are doubled):

| H | U values | 2E₁ | 2E₂ | 2E₃ |
|---|---|---|---|---|
| -1 | -1,0,1 | 0,0,2 | 2,0,2 | 0,0,2 |
| -1/2 | -1,-1/2,0,1 | 0,1,0,2 | 2,2,0,2 | 2,2,0,2 |
| 0 | -1,0,1 | 0,2,2 | 0,0,0 | 2,2,0 |

All exponents are at most 1. The finite table inequality is checked in [ExponentVertices.lean](lean/ExponentVertices.lean); the piecewise-affine argument is not machine-checked.

To compare actual and ideal nodes, use the max-expression with the same actual poles first. If the perturbed third node is the current interpolation node, its product of four numerator maxima divided by the node itself grows by at most θ³; its denominator maxima cannot decrease. If it is another node, one numerator maximum grows by at most θ. This comparison does not assume that moving q leaves it on the same side of t. The actual node separation costs at most 4² in the two Lagrange denominators. Combining factors gives A_i≤4·2⁴·4²·4³ M=65536M. Since compatible responses differ by at most 2ε at the three nodes, the risk is at most 393216 Mε, and also at most 1/2 using the constant estimator.

## 3. Common lower bound, including private randomization

We give a common fixed-prior argument. Define θ=(a,b,c), let K be the cube of radius 1/32 in each coordinate around (5/2,5,21/4), and K_in the concentric cube of radius 1/64. Use the rational normal form

```math
Q_\theta(z)=z^2+bz+c,\qquad f_\theta(z)=\frac{z(z+a)}{Q_\theta(z)}.
```

On K the polynomial has roots −r₁,−r₂ with 1<r₁<2<a<3<r₂<4. For example the center has values 5/4,−3/4,−3/4,5/4 at −1,−2,−3,−4; all signs survive the box perturbation. Consequently its partial fraction form is a positive normalized two-pole mixture: the weight at r₁ is (a−r₁)/(r₂−r₁) and the other is its complement.

For static designs use λ=4/M, for adaptive designs λ=M. Independently of the seed, choose a fair label + or −, uniform θ in K and k independent uniform noise coordinates on [−ε,ε]. Select the response fθ(λt) for +, or 1−fθ(λ/t) for −. Both scales are legal because the two possible pole sets are rᵢ/λ or λ/rᵢ, within [1/M,M]. This is a distribution over fixed legal inputs, not an adversary reacting to the actual seed.

### Algebraic perturbation

For nonnegative roots u,v let

```math
P(z)=\frac{(z-u)(z-v)}{(1+u)(1+v)}=p_2z^2+p_1z+p_0.
```

Its coefficients have absolute sum one, signs +,−,+, and P(−1)=1. Put W=Qθ(−a), A=P(−a)/W, B=A−p₂, C=(b−a)A+ap₂−p₁. The exact identity is

```math
AQ_\theta(z)-(z+a)(Bz+C)=P(z).
```

It is verified after clearing W in [Algebra.lean](lean/Algebra.lean). The entire box has W<−7/8 because |W+1|≤114/1024. The coefficient signs imply A<0 and |A|<7.4, |B|<8.4, |C|<20 (the two terms (b−a)A and ap₂−p₁ are of opposite sign). Thus from any θ∈K_in the perturbation θ′=θ+δ(A,B,C), for 0<δ≤1/1280, stays in K. Cross multiplication yields

```math
f_{\theta'}(z)-f_\theta(z)=
\frac{\delta zP(z)}{Q_\theta(z)Q_{\theta'}(z)}.
```

All Q values on the positive axis exceed 1; on [1,3] they are below 49. Quadratic interpolation at 1,2,3 gives P(−1)=6P(1)−8P(2)+3P(3), so a coordinate z* in {1,2,3} has |P(z*)|≥1/17. The perturbation separates the response there by at least δ/(17·49²).

### Select the difficult direction

Fix a seed. For static probes sort the queries (including repeats). For three, one of the two reciprocal branches has product of three probes at most 1. For four, one has product of its middle two at most 1. In either case the label matches the difficult branch with probability at least 1/2. With λ=4/M and sorted normalized probes, take u,v to be the two largest. At them P vanishes. For the three-point problem the remaining normalized point x satisfies xuv≤64/M³, so |xP(x)|≤64/M³. For the four-point problem either remaining point satisfies xu≤16/M², and |xP(x)|≤xu. Denominators only decrease these bounds.

In the adaptive case the first probe depends only on the seed; select the difficulty label so its normalized coordinate z₁ is at least M (the corresponding direction is at least 1 before multiplication by M). After the entire record exists, choose u=z₂, v=z₃. They may depend on recorded noisy answers. At z₁≥1, |z₁-u|/(1+u)≤z₁ and similarly for v. Therefore the normalized discrepancy factor is at most z₁³/z₁⁴≤1/M. The other two probes have zero discrepancy. The difficult label is chosen for the analysis from the seed alone, not from θ or the noise; the actual prior always gives both labels equally.

In all three cases there is a uniform bound

```math
\frac{|z_iP(z_i)|}{Q_\theta(z_i)Q_{\theta'}(z_i)}
\le C_0 M^{-p},
```

with (p,C₀)=(3,64),(2,16),(1,1). Set δ=min(M^p ε/(2C₀),1/1280); then all queried values differ by at most ε/2.

### From indistinguishable records to average loss

Fix a seed, a label and an actual answer record. The conditional density of the record given θ is constant on the parameters that are compatible with all observed answers, and zero elsewhere. For sequential queries this follows from multiplying the independent uniform conditional noise densities at the query chosen from the earlier answers. Each compatibility condition is two linear inequalities in θ after multiplying the strictly positive denominator. Hence the posterior is uniform on a convex polytope B_* in K for almost every record; as usual the likelihood formula is used only where its normalization is positive.

Consider the event of a difficult label, θ∈K_in and all noise coordinates of magnitude at most ε/2. The event has probability at least (1/2)(1/8)2^(-k). It ensures θ and the perturbation θ′ both belong to B_*: the same record is possible at both parameters, even with adaptive choices, since reproducing the earlier answers reproduces the queries. This event is used only to lower bound the probability of records with large posterior width; we do not additionally condition the posterior on this event.

For each such record, some one of the three evaluation coordinates has posterior response width W_*≥δ/(17·49²). On K, the positive denominators at that evaluation coordinate differ by at most a factor 2 (all positive coefficients of Q have max/min ratios at most 2). Fix the estimator's response at the selected coordinate. Either the maximum or the minimum of the posterior response differs from that estimate by at least W_*/2; choose its parameter θ_e. The contracted set 7θ_e/8+B_*/8 has relative volume 1/512 in the full-dimensional posterior. By the linear-fractional identity along segments, the response on this contracted subset differs from the endpoint by at most 2W_*/7. (In fact the factor is at most 2/(7+2).) Thus conditional average absolute error is at least (1/512)(1/2−2/7)W_*≥W_*/2560. This is a bound on the actual average loss, not just on the posterior diameter. It also bounds the uniform loss. Extrema here are taken on the compact posterior; whichever of the three coordinates works yields the same lower bound on conditional uniform risk, without choosing a measurable maximizing t over an uncountable set.

Integrate over records and seeds. The joint prior is independent of the seed, so the worst expected loss dominates its prior average. For k≤4 the event probability is at least 1/256, and δ≥min(M^p ε,1)/1280. We obtain the common absolute lower bound

```math
R\ \ge\ \frac{\min(M^p\varepsilon,1)}
{256\cdot2560\cdot1280\cdot17\cdot49^2}.
```

This proves the matching order in the three private-randomized and hence also the three deterministic cases. The argument does not require the adversary to change noise with the seed.

## 4. Reproducibility and limits

- [Lean source and replay instructions](lean/README.md): five modules and ten public theorem checks passed on Lean 4.19.0, mathlib v4.19.0. Included are reciprocal closure, the two-root avoidance lemma, pair-loss algebra, cleared perturbation and midpoint identities, and the finite exponent-table inequalities. No statement of the full minimax theorem is claimed to be machine-verified. The continuous inequalities, legal-model perturbation, posterior integration and minimax quantification still require full formalization.
- [Exact arithmetic checker](verify.cjs) checks the symbolic polynomial identity and integer coefficient bounds, including the interpolation identity. Run node verify.cjs and compare [verify.log](verify.log). This is not a proof of the whole theorem.
- The orders here concern the scalar two-pole response with arbitrary positive real probe positions. They do not establish inference-time acceleration, head recovery, general multihead attention, finite sequence length constraints, or optimal numerical constants. No external peer review or global priority claim is made.

## Related work

Rational interpolation, Stieltjes recovery, adaptive information and distributional lower bounds are classical methods. Related literature includes [Grabovsky, Stieltjes function reconstruction](https://arxiv.org/abs/2101.02775), [Kim–Kim](https://arxiv.org/abs/2608.03294v3), [Krieg–Novak–Ullrich, adaptive information](https://arxiv.org/abs/2406.07108), and [Plaskota–Siedlecki](https://arxiv.org/abs/2303.16328). These links are context, not claims that the papers establish the same minimax orders. A limited internal literature search found no direct matching theorem with these particular quantifiers; global priority is open. Corrections and earlier references are welcome.

AI systems contributed to mathematical development, checks, literature review and writing. Reuse follows the [repository license](../LICENSE.md) for original documentation and code only.
