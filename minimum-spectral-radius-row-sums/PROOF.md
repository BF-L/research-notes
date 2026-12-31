# Proof of the variational equality and the minimizer characterization

Let $d_1\le\cdots\le d_n$ be nonnegative, $n\ge1$, let $D=\sum_i d_i$, and let $K$ be the symmetric entrywise nonnegative real matrices with row sums $d$. Define $T$ by the reflected interval lengths as in the README. Put $C=\{x:0\le x_1\le\cdots\le x_n,\ \|x\|_2=1\}$. Then

$$\min_{A\in K}\rho(A)=\max_{x\in C}x^\top T x=:\lambda.$$

Both extrema are attained. For each maximizing $x\in C$ and every $A\in K$, one has $\rho(A)=\lambda$ if and only if $Ax=\lambda x$.

## 1. Variational formulation and minimax

On the probability simplex $Y$, write $x_i=\sqrt{y_i}$ and $F(A,y)=x^\top Ax$. Symmetry and entrywise nonnegativity give $\rho(A)=\max_Y F(A,y)$ by the spectral theorem and replacing vector coordinates by their absolute values. The sets $K,Y$ are compact convex and nonempty; $F$ is continuous, linear in $A$ and concave in $y$ by the concavity of geometric means. Minimax therefore yields a saddle value $l=\min_K\max_Y F=\max_Y\min_K F$ with both extrema attained. In particular every pair of optimizers is a saddle pair. The accompanying Lean proof uses finite separation and compactness to establish this step, instead of assuming a minimax axiom (`Minimax34.lean`).

## 2. Order of the dual optimizer

Fix any saddle pair $(A,y)$ and let $x=\sqrt{y}$. Rayleigh equality gives $Ax=lx$. For the cost $x_i x_j$, symmetrizing an arbitrary transport matrix with both marginals $d$ preserves the cost. Hence an optimal symmetric transport also minimizes over all such transports. If $x_i>x_k$ and $A_{ij}A_{kh}>0$, then $x_j\le x_h$; otherwise swapping a positive mass from $(i,j),(k,h)$ into $(i,h),(k,j)$ strictly decreases the cost. Multiply the inequality by $A_{ij}A_{kh}$ and sum over $j,h$. This gives $l x_i d_k\le l x_k d_i$.

If $D>0$, the constant unit vector establishes $l\ge D/n>0$. Some $x_i>0$, and the inequality implies $d_k=0$ whenever $x_k=0$. Conversely a zero degree forces an entire row to vanish and then $x_k=0$ by the eigen-equation. Thus $x_i>x_k$ forces $d_i>d_k$ (on positive degrees by the displayed inequality, and on zero degrees by the support statement). This proves that every dual optimizer is ordered as claimed, with ties for equal degrees. If $D=0$, the unique feasible matrix is zero.

## 3. Reflection simultaneously attains all tail bounds

Let $s_a=\sum_{i\ge a}d_i$. The mass of the tail block with row indices $i\ge a$ and column indices $j\ge b$ is at least $\max(0,s_a+s_b-D)$ for any transport with these marginals, by inclusion-exclusion. The reflection matrix is symmetric with marginals $d$ and attains every such bound: its tail block is the intersection length of $[D-s_a,D]$ and $[0,s_b]$. Write an ordered nonnegative vector as $x_i=\sum_{a\le i}\delta_a$, with all $\delta_a\ge0$. Summing the tail inequalities with weights $\delta_a\delta_b$ yields $x^\top T x=\min_{A\in K}x^\top Ax$. Step 2 guarantees an ordered dual optimizer, so its maximum over $C$ equals $l$. Every maximizer over $C$ in turn defines a dual optimizer with $y_i=x_i^2$.

## 4. All minimizers

For any such fixed maximizing $x$, a primal minimizer has $Ax=lx$ by the saddle property and Rayleigh equality. Conversely, if $Ax=lx$ and $D>0$, restrict to the positive-degree support, on which $x$ is strictly positive. Conjugating by the positive diagonal with entries $x_i$ gives a nonnegative matrix with constant row sum $l$; its spectral radius is $l$ by the constant eigenvector and the maximum row-sum bound. Restoring zero rows and columns only adds zero eigenvalues. The all-zero case is immediate. This proves both directions, with the same maximizing vector testing every feasible matrix.

The matrix $T$ is an auxiliary transport minimizer for each fixed ordered $x$, not necessarily itself a minimizer of the spectral radius. For example, with $d=(1,2,3,4)$ the cone optimum is $1+\sqrt{7/2}$ whereas the spectral radius of $T$ is larger. The final proof does not rely on this example.

Formal correspondence: `Reflected.lean` (tail cost), `Saddle.lean` and `Minimax34.lean` (compactness and minimax), `EveryPair21.lean` and `Value35.lean` (order and value), `Spectral35.lean` and `SpectralEndpoint.lean` (spectral formula and full endpoints). Consult the README for the exact theorem statements and trust boundary.
