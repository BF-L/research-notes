# Residual certificates on the nonnegative monotone cone

## Theorem and use
For a finite nonempty index range, let T be symmetric with nonnegative entries, let x be a given strictly positive nondecreasing vector, and take its Rayleigh quotient l. Form r = Tx - l x. The candidate x maximizes the quotient on the nonnegative nondecreasing cone exactly when every prefix sum of r is nonnegative and the sums vanish at strict rises of x and at the last endpoint. An entire constant block can be checked using its internal prefix sums and its total. In Lean the zero shifted quadratic form at x specifies l. The bound on competitors is homogeneous and includes the zero vector.

## Mathematical context
Necessity uses feasible one-sided variations and complementary slackness at order constraints. Sufficiency uses the classical weighted-square (ground-state) inequality and summation by parts. There is also a general concave formulation: in coordinates z_i = x_i^2 with sum z_i = 1 the off-diagonal terms are nonnegative multiples of geometric means, and the order constraints are linear. These established principles explain the scope of the result. The Lean theorem verifies a supplied candidate. Finding such a candidate and the uniform bit-complexity analysis are separate tasks; the latter is archived separately.

## Reproduce
Use bash, sha256sum, Lean 4.24.0 on PATH and a compatible prebuilt mathlib directory. Set MATHLIB to its absolute path. Verify package files and run:

    sha256sum -c SHA256SUMS
    bash build.sh

The script starts with an empty temporary directory and builds Residual42, Matrix43, Residual43, then Check. Check imports the newly built module and applies the exported declaration. External mathlib and its dependencies are loaded from their caches. The original compiler reported the Linux x86-64 release at commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b. lean-toolchain records the Lean release. lake-manifest.json records mathlib's dependencies. The cached mathlib root had no Git metadata; its own exact commit was not established by the author build.

## Evidence and attribution
build.log is the author clean-build record. All four invocations returned zero. The theorem reports propext, Classical.choice, Quot.sound. The two unused-tactic warnings are retained in the log. A non-author independent clean rebuild subsequently compiled all three project modules and a separate invocation file, each with exit code 0. See independent.log and Independent45.lean. The cache versions and manifest were compared; Mathlib itself lacked Git metadata.

## Argument and attribution

Let $r=Tx-\lambda x$. Necessity follows by decreasing any nonempty coordinate prefix by a small positive amount, and increasing it at a strict order breakpoint or the final endpoint. The feasible first variations show all prefix residual sums are nonnegative and the breakpoint sums vanish.

For sufficiency, symmetry and nonnegativity give the weighted-square identity

$$\sum_i\frac{(Tx)_i}{x_i}y_i^2-y^T T y=\sum_{i<j}T_{ij}x_ix_j\left(\frac{y_i}{x_i}-\frac{y_j}{x_j}\right)^2\ge0.$$

Subtract $\lambda\|y\|^2$ and sum the resulting residual term by parts within each constant block of $x$. Each contribution is nonpositive by the prefix conditions and the order of $y$. Thus the candidate is a global maximizer. This is a standard ground-state inequality and first-order/concavity argument, not a claim of a new general optimization principle. See Keller, Pinchover and Pogorzelski, [arXiv:1708.09664, Proposition 4.8](https://arxiv.org/abs/1708.09664), for the positive-function transform context. The specific purpose here is a machine-checked finite optimality certificate for the [weighted spectral-radius problem](../README.md). The complexity proof and candidate search algorithm are outside this release.

AI-assisted, not peer reviewed; no global priority claimed. [Parent project's license scope](../LICENSE.md) applies.
