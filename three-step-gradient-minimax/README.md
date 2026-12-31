# Exact restricted-domain minimax for three prescribed gradient steps

## Statement

Let $E$ be a nonzero finite-dimensional real Euclidean space, $f:E\to\mathbb R$ be convex and differentiable, and its gradient be 1-Lipschitz. Assume $f$ attains its minimum $f_*$, and $f(x_0)>f_*$. For three predetermined real steps $h=(a,b,c)$, set $x_{i+1}=x_i-h_i\nabla f(x_i)$. Let $W(a,b,c)$ be the supremum over admissible $f,x_0$ of the normalized terminal-gradient score

$$
\frac{\|\nabla f(x_3)\|^2}{2(f(x_0)-f_*)}.
$$

On the domain $a\ge0,\ b,c\ge\sqrt2$, the unique minimax sequence is

$$
h_*=(3/2,\,1+\sqrt2,\,\sqrt2),\qquad
W(h_*)=\frac1{6+4\sqrt2}.
$$

The optimum is attained by a quadratic. Every other triple in the stated domain has an admissible example with a strictly greater score. The Lean formulation works for every nontrivial real inner product space; this includes each fixed positive Euclidean dimension. No conclusion is claimed outside the stated step domain or for a general number of steps.

The candidate and its guarantee were already given by Grimmer–Shu–Wang, [arXiv:2410.16249, §§3.2.3, 4.3, Conjecture 2](https://arxiv.org/abs/2410.16249). The proposed increment is the universal lower bound and strict uniqueness on this restricted domain, not discovery of the candidate or global optimality over all triples. The upper bound is formalized and certified here, independently of taking a literature statement as an assumption.

## Proof outline

Let $r=\sqrt2$, $d=r-1$, $B=b-1$, $C=c-1$ and $t=rd/2=1-r/2$, so $t^2=(6+4r)^{-1}$.

A capped quadratic is the quadratic $x^2/2$ for $x\le u$, with affine tangent extension $ux-u^2/2$ for $x\ge u$. Its derivative is $\min(x,u)$. The usual quadratic, this capped quadratic, and its reflection supply five exact inequalities. Assuming a uniform bound $W\le t^2$, they imply

- $1\le t^2(1+2(a+b+c))$;
- $((a-1)BC)^2\le t^2$;
- $\min(BC,1)^2\le t^2(1+2a)$;
- when $a>2$, $((a-1)/(1+b+c))^2\le t^2$;
- if $(a,b,c)=(3/2,r,1+r)$, then $r^2\le t^2(4+2r)$.

The inequalities force $a=3/2$, $BC=dr$, $B+C-d=r$, and $(B-d)(C-d)=0$; the fifth excludes the exchanged pair. For $a>2$, the reflected capped quadratic at $u=(a-1)/(1+b+c)$ provides the final strict exclusion. One-dimensional witnesses are lifted along a unit vector; all are actual smooth convex functions, not abstract oracle data.

For the candidate upper bound, define $Q_{ij}=f_i-f_j-\langle g_j,x_i-x_j\rangle-\|g_i-g_j\|^2/2$. Convexity and the 1-Lipschitz gradient imply $Q_{ij}\ge0$. The exact certificate is

$$
2Q_{01}+Q_{10}+rQ_{12}+Q_{13}+rQ_{31}+
(2+2r)Q_{23}+(2+r)Q_{32}
= f_0-f_3-\frac{5+4r}{2}\|g_3\|^2.
$$

Adding $f_3-f_*-\|g_3\|^2/2\ge0$ gives the candidate bound. A quadratic with unit-axis initialization has precisely that score.

## Formal verification

- `R082.lean`: exact real-variable elimination and uniqueness from the five inequalities, valid for the whole specified unbounded domain.
- `Model.lean`: the analytic model is exactly `ConvexOn ℝ Set.univ f`, `HasFDerivAt f (innerSL ℝ (g x)) x` at every x, and `LipschitzWith 1 g`. Both directions of equivalence with the two-sided first-order remainder condition are proved, together with interpolation and zero gradient at a true minimum.
- `Witness.lean`: explicit admissible real functions, extension along a unit vector, exact three-step trajectories, five inequalities.
- `Upper.lean`: exact seven-term interpolation certificate, upper bound, quadratic attaining it, and the final restricted-domain minimax result. `R082.exact_sqrt2` states the concrete optimum and its uniqueness; `R082.candidate_isGreatest` gives a greatest element of the actual normalized-score set; `R082.other_steps_strict` gives a genuine strictly worse admissible example for every differing legal triple.

The source was checked with Lean 4.24.0 and mathlib v4.24.0. The compiler output in `check.log` is an actual complete replay with the four source modules and seven `#print axioms` lines. Audited theorems depend only on the standard `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, custom axioms, or `native_decide` are used.

To replay in a fresh directory with Lean/Elan and Git available:

```sh
lake update
lake build
lake env lean Upper.lean
```

The fresh-environment dependency fetch and Lake manifest invocation have not been separately tested; the recorded full replay used Lean directly with the official mathlib cache. SHA-256 hashes identify the four verified source files.

This is an AI-assisted research note, not peer-reviewed. No assertion of global priority is made.
