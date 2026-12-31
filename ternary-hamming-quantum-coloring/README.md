# Quantum colorings of ternary Hamming graphs at the critical distance

**Research note · December 31, 2026.** AI-assisted candidate proof; not peer-reviewed and not Lean-formalized. Independent verification and pointers to prior work are welcome. The scope is the ternary case of Question 6.2 in [Cao, Feng, Huang, Yang and Zhang, arXiv:2510.14209v2](https://arxiv.org/abs/2510.14209v2), not the full question for all alphabet sizes.

## Statement

For every integer $m\ge 1$, set $n=3m$ and $d=2m$. Then, in the finite-dimensional projection model of Definition 2.2 in the cited paper,

$$
\chi_Q(H(n,3,d))=2n=6m.
$$

The vertices of $H(n,3,d)$ are $\mathbb F_3^n$, with adjacency precisely at Hamming distance $d$. A quantum $r$-coloring consists of Hermitian projections $P_a(x)$ on a common positive finite-dimensional complex space of dimension $k$. For each vertex $x$, the projections for different colors are pairwise orthogonal and sum to $I$; for adjacent $x,y$ and each color $a$, $P_a(x)P_a(y)=0$. We impose neither equal ranks nor commutation between projections at different vertices.

Theorem 1.3(1) of the source supplies the upper bound $2n$. The lower bound in its Question 6.2 specializes to $2n-1$. We rule out equality in this lower bound. Unlike the sufficiently-large-$n$ eigenvalue statements in Lemma 1.6 and Theorem 1.7(2) of the source, the following elementary convolution argument also handles all small lengths.

## 1. Spectral minimum

Let $A$ be the normalized adjacency averaging operator. For $0\le j\le n$, let $W_j$ be the space spanned by the characters whose frequency has exactly $j$ nonzero coordinates. A uniformly chosen distance-$d$ increment has exactly $m$ zero coordinates and $2m$ nonzero coordinates, the latter being independently uniform in $\{1,2\}$ conditional on the support. At a nonzero frequency coordinate, the mean character value over a nonzero increment is $-1/2$. Consequently the normalized eigenvalue on $W_j$ is

$$
u_j(n)=\frac{[z^j](1+z)^m(1-z/2)^{2m}}{\binom nj}
=\frac{[z^j](1-3z^2/4+z^3/4)^m}{\binom nj}.
$$

Write $b_n=1/[2(n-1)]$. Direct coefficient extraction gives $u_0=1$, $u_1=0$, $u_2=-b_n$, $u_3=b_n/(n-2)$ and, when $n\ge6$, $u_4=3b_n/[2(n-2)]$. At $n=3$ the third-weight value has the same absolute value as $u_2$ but positive sign.

We prove by induction on $m$ that $|u_j(n)|\le b_n$ for $j\ge2$, strictly for $j\ge5$. For $n\ge6$ and $5\le j\le n$, split off the last three-coordinate factor. Let

$$
p_h=\frac{\binom3h\binom{n-3}{j-h}}{\binom nj}.
$$

The convolution identity is

$$
u_j(n)=p_0u_j(n-3)-\tfrac14 p_2u_{j-2}(n-3)+\tfrac14p_3u_{j-3}(n-3).
$$

Omit zero-probability terms. Each remaining index is at least two, so the induction hypothesis applies. Since the chance that at least one distinguished coordinate is sampled is at least the chance $j/n$ that one given distinguished coordinate is sampled,

$$
|u_j(n)|\le b_{n-3}\left(1-\tfrac34(1-p_0)\right)
\le b_{n-3}\left(1-\frac{15}{4n}\right)
< b_{n-3}\left(1-\frac3{n-1}\right)=b_n.
$$

The strict inequality is equivalent to $n>5$. Together with the low weights and base case, this proves that the least normalized eigenvalue is $-b_n$ and its entire eigenspace is $W_2$.

## 2. The equality case of the quantum Hoffman bound

We use the quantum Hoffman bound of Elphick and Wocjan. For a related matrix-valued equality analysis see [Zeiss, Lemma 7.3, equations (7.4)–(7.6)](https://arxiv.org/pdf/2609.15757#page=30). The application here treats the constraints separately for each color.

Equip matrix-valued functions on the vertex set with the Hilbert–Schmidt inner product averaged over the vertices. Let $M_a=\mathbb E_x P_a(x)$. Edge orthogonality and the spectral decomposition give

$$
0=\langle P_a,AP_a\rangle
\ge (1+b_n)\|M_a\|_F^2-b_n\|P_a\|^2.
$$

Since $\sum_a M_a=I$ and $\sum_a\|P_a\|^2=k$, summing over colors gives

$$
0\ge (1+b_n)\sum_a\|M_a-I/r\|_F^2
+k((1+b_n)/r-b_n).
$$

Thus $r\ge2n-1$. If equality holds, every color must have

$$
M_a=I/(2n-1),\qquad P_a-M_a\in W_2
$$

entrywise. Indeed both the sum of squared deviations above and each nonnegative spectral slack must vanish.

## 3. Restriction of the weight-two space to a sphere

Sphere reconstruction for Hamming eigenfunctions has a related precedent in [Vasil'eva (2015), formulas (12), (19), Theorems 2–3 and Lemma 5](https://www.mathnet.ru/php/getFT.phtml?jrnid=ppi&option_lang=eng&paperid=2178&what=fullt#page=5). The lemma we need is injectivity for the sphere of radius $d=2m$, which can exceed weight two. We give a direct argument for the ternary case.

Translate the center to zero. A basis of the zero-mean functions on one coordinate is $q=(2,-1,-1)$ and $h=(0,1,-1)$, indexed by $0,1,2$. Every element of $W_2$ has a unique expansion

$$
\sum_{i<j}u_{ij}h_i h_j+\sum_{i\ne j}v_{ij}h_iq_j+
\sum_{i<j}c_{ij}q_iq_j.
$$

Suppose this function vanishes on the distance-$d$ sphere. Fix the zero set $S$ of size $m$. On the other $2m$ positions, the $h_i$ independently range over $\{-1,1\}$ and $q_i=-1$. Compare coefficients of the resulting sign polynomial.

Any two positions can be simultaneously nonzero, so all $u_{ij}=0$. Fix a nonzero position $i$. The linear coefficient implies $\sum_{j\ne i}v_{ij}q_j=0$. Among the other $n-1$ positions, the zero set ranges over all $m$-subsets. Swapping one zero and one nonzero position forces $v_{ij}$ to be constant in $j$. Since $2m-(2m-1)=1$, this constant is zero.

Extend $c_{ij}$ symmetrically to ordered pairs. Compare the remaining constant term for zero sets $T\cup\{i\}$ and $T\cup\{j\}$ with $i\ne j$. Dividing their difference by $3$ and writing $\delta_\ell=c_{i\ell}-c_{j\ell}$ yields

$$
3\sum_{\ell\in T}\delta_\ell=\sum_{\ell\notin\{i,j\}}\delta_\ell,
\qquad T\subseteq[n]\setminus\{i,j\},\quad |T|=m-1.
$$

For $m=1$ the right side has just one term, which vanishes. For $m\ge2$, swapping an element of $T$ with one outside forces all $\delta_\ell$ to be equal. Since $3(m-1)-(n-2)=-1$, they are zero. All unordered-pair coefficients $c_{ij}$ are therefore equal. On the sphere, $\sum_i q_i=0$ and $\sum_i q_i^2=2n$, so $\sum_{i<j}q_iq_j=-n$. The common coefficient is zero. This proves injectivity.

## 4. Excluding equality by idempotence

Assume a quantum coloring with $r=2n-1$ colors exists. Fix a color and a vertex $x$, suppressing the color subscript. The matrix-valued function $M(y)=P(x)P(y)$ has mean $P(x)/(2n-1)$ and its centered part is entrywise in $W_2$. By edge orthogonality it vanishes at distance $d$ from $x$. No assumption of positivity of general products of projections is needed.

The sum of the weight-two characters at $y-x$ is in $W_2$. At distance $j=d_H(x,y)$ it equals

$$
K_2(j)=[z^2](1+2z)^{n-j}(1-z)^j
=\frac{(2n-3j)^2-4n+3j}{2}.
$$

As $K_2(d)=-n$, the function on the right below has the same mean and the same zero restriction to the distance-$d$ sphere as $M$. Their difference is entrywise in $W_2$, so the injectivity just proved gives

$$
P(x)P(y)=\frac{1+K_2(d_H(x,y))/n}{2n-1}P(x).
$$

Take $y$ at distance one. The coefficient is

$$
c=\frac{(2n-3)(n-2)}{n(2n-1)}.
$$

For $n\ge3$, $0<c<1$: the denominator minus the numerator is $6(n-1)$. Right multiplication by $P(y)$ and idempotence give $cP(x)=c^2P(x)$. Hence $P(x)=0$ at every vertex, contradicting the nonzero color mean. Consequently $r=2n-1$ is impossible and the integer lower bound is $2n$.

## 5. Matching upper bound

The upper bound $2n$ follows from Theorem 1.3(1) of the source. For completeness, use the vector with entries $\omega^{x_i},\omega^{-x_i}$ for $i=1,\dots,n$, where $\omega$ is a primitive third root of unity. The inner product of the vectors for adjacent points is $2(n-d)-d=0$. At each vertex, multiply a normalized $2n$-dimensional Fourier matrix on the left by the diagonal matrix of these phases. The column projections form a quantum $2n$-coloring: each vertex has an orthonormal basis, and same-column inner products vanish for adjacent vertices.

Combining the bounds proves the stated ternary case.

## Reproducibility and limitations

Run the [finite spectral regression](check-spectrum.js) using Node.js:

~~~text
node check-spectrum.js
2500
~~~

This checks all weights for $1\le m\le40$ by exact integer arithmetic. It is a regression test, not a substitute for the all-order proof. The mathematical argument has undergone internal AI-assisted proof review; neither Lean formalization nor independent human peer review has been completed.

The result addresses only the ternary critical-distance family. It does not determine the exact value for general $q\ge4$. The cited spectral bound and the existing upper bound are prior work; the candidate contribution is the all-order spectral separation and the exclusion of equality via restriction injectivity and idempotence. A targeted literature search through December 31, 2026 did not locate this exact all-length ternary conclusion. In particular, [Cao–Feng–Tan (2024)](https://arxiv.org/abs/2412.09904) treat binary distance graphs, [Ning–Koolen–Zhang (2026)](https://arxiv.org/abs/2605.28402) treat binary Hamming and particular quaternary Cayley graphs, and [Zeiss (2026)](https://arxiv.org/abs/2609.15757) treats balanced-difference generalized Hadamard graphs, a different adjacency condition. This limited search cannot establish global priority. Corrections and earlier or stronger references are especially welcome.

## References

- Cao, X.; Feng, K.; Huang, H.; Yang, Y.; Zhang, Z. *On the quantum chromatic number of Hamming and generalized Hadamard graphs*, [arXiv:2510.14209v2](https://arxiv.org/abs/2510.14209v2), 2026. Definition 2.2, Theorem 1.3(1), Question 6.2.
- Elphick, C.; Wocjan, P. *Spectral lower bounds for the quantum chromatic number of a graph*, Journal of Combinatorial Theory, Series A 168 (2019), 338–347. [DOI](https://doi.org/10.1016/j.jcta.2019.06.008).
- Zeiss, J. A. *Optimal entanglement-assisted source coding under a balanced-difference promise*, [arXiv:2609.15757](https://arxiv.org/abs/2609.15757), Lemma 7.3.
- Vasil'eva, A. Yu. (2015), [Reconstruction of eigenfunctions of a q-ary n-dimensional hypercube](https://www.mathnet.ru/php/getFT.phtml?jrnid=ppi&option_lang=eng&paperid=2178&what=fullt#page=5), formulas (12), (19), Theorems 2–3, Lemma 5.

## License

Original code and text follow the repository's [license scope](../LICENSE.md). Third-party material is excluded. LBF is the repository maintainer; AI assistance is disclosed above.
