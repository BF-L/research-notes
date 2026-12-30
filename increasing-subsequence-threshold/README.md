# Sharp weak-law threshold for increasing subsequences of random permutations

Research note R73 · 29 December 2026 (UTC) · AI-assisted work, released for independent verification. Repository maintainer: LBF.

## Lean 4 verification

The updated [reproducible Lean 4 artifact](lean/README.md) now includes all 34 proof modules, a pinned toolchain, a SHA-256 source manifest and clean-build logs. Both Pinsky second-moment inputs are proved within Lean. In [FullMomentThreshold.lean](lean/FullMomentThreshold.lean), `R73.smallMoment`, `R73.windowMoment`, `R73.weak_iff` and `R73.zero_iff` require only the eventual admissibility of the sequence # Sharp weak-law threshold for increasing subsequences of random permutations

Research note R73 · 29 December 2026 (UTC) · AI-assisted work, released for independent verification. Repository maintainer: LBF.

## Lean 4 verification

K`$ (# Sharp weak-law threshold for increasing subsequences of random permutations

Research note R73 · 29 December 2026 (UTC) · AI-assisted work, released for independent verification. Repository maintainer: LBF.

## Lean 4 verification

0<K(n)\le n`$); no additional moment or grouping assumptions remain. Two clean replays of the exact proof sources completed `lake build` successfully with all 34 proof modules, 186 build axiom reports, and five final axiom reports; only standard Lean axioms occur. This confirms the two equivalences stated below, not external peer review or a priority claim.

## Result

Let $`\pi`$ be uniform on the symmetric group $`S_n`$. For $`1\le k\le n`$, let $`Z_{n,k}`$ count the increasing subsequences of length $`k`$, i.e. the index sets $`i_1<\cdots<i_k`$ for which $`\pi(i_1)<\cdots<\pi(i_k)`$. Then $`\mathbb E Z_{n,k}=\binom nk/k!`$.

**Theorem.** For any integer sequence $`1\le k_n\le n`$,

```math
\frac{Z_{n,k_n}}{\mathbb E Z_{n,k_n}}\xrightarrow{\mathbb P}1
\quad\Longleftrightarrow\quad k_n=o(n^{2/5}).
```

Moreover,

```math
\frac{Z_{n,k_n}}{\mathbb E Z_{n,k_n}}\xrightarrow{\mathbb P}0
\quad\Longleftrightarrow\quad k_n/n^{2/5}\longrightarrow\infty.
```

The first implication from the small-$`k`$ condition is Pinsky's 2006 result [1]. The exact matching condition was still posed as open in Ottolini–Starr, September 2026 [3, p. 5]. The note supplies the missing necessity and the supercritical implication by counting permutation points in a diagonal band. It also gives quantitative separation at the critical scale. We make no claim about the existence or value of a critical limiting distribution.

## 1. A reformulation due to Pinsky

Write $`P`$ for the uniform measure on $`S_n`$. Independently sample a uniform $`k`$-subset of positions, sort the values at these positions in increasing order, and leave the other positions unchanged. Let $`Q`$ be the law of the resulting permutation. For fixed selected positions, any permutation increasing there has exactly $`k!`$ preimages, and any other permutation has zero preimages. Thus the likelihood ratio is

```math
L(\pi)=\frac{Q(\pi)}{P(\pi)}=\frac{k!Z_{n,k}(\pi)}{\binom nk}=\frac{Z_{n,k}(\pi)}{\mathbb E_P Z_{n,k}}.
```

Let $`\delta=d_{\rm TV}(P,Q)=\frac12\sum_\pi|P(\pi)-Q(\pi)|`$. Since $`L\ge0`$ and $`\mathbb E_P L=1`$,

```math
\delta=\mathbb E_P(1-L)_+,\qquad 1-\delta=\mathbb E_P\min(1,L).
```

Both integrands are bounded by one, so along any sequence $`\delta\to0`$ iff $`L\to1`$ in $`P`$-probability, and $`\delta\to1`$ iff $`L\to0`$ in $`P`$-probability. For the first equivalence, the reverse implication from $`\delta\to0`$ follows from $`\mathbb E_P|L-1|=2\delta`$; for the second, apply Markov's inequality to $`\min(1,L)`$. This sorting model and the weak-law equivalence are from Pinsky [1, Proposition 1; 2, Proposition P and Remark].

## 2. A diagonal-band statistic

For an integer $`w\ge0`$, put $`a_{ij}=\mathbf{1}_{\{|i-j|\le w\}}`$ and $`X(\pi)=\sum_{i=1}^n a_{i,\pi(i)}`$. Under $`P`$, let $`\mu=\mathbb E_P X`$. Each row has at most $`2w+1`$ ones, hence $`\mu\le2w+1`$.

For $`n\ge2`$, double-center the matrix by setting $`b_{ij}=a_{ij}-a_{i\cdot}-a_{\cdot j}+a_{\cdot\cdot}`$, where a dot denotes averaging. Its row and column sums vanish, and $`X-\mu=\sum_i b_{i,\pi(i)}`$. Write $`B=\sum_{i,j}b_{ij}^2`$. The diagonal terms of the squared sum have expectation $`B/n`$. For the cross terms, each ordered pair of distinct images is uniform, so their sum is

```math
\frac{1}{n(n-1)}\sum_{i,j} b_{ij}\sum_{r\ne i,\ s\ne j}b_{rs}
=\frac{B}{n(n-1)}.
```

The last step uses the zero row and column sums. Also $`b`$ is orthogonal to $`a-b`$ for the entrywise inner product, because $`a-b`$ is a sum of row and column functions. Consequently

```math
\mathrm{Var}_P X=\frac{B}{n-1}\le\frac{n\mu}{n-1}.
```

**(1)**

In particular, for $`n\ge k\ge400`$ and $`w=\lceil2n/\sqrt{k}\rceil`$,

```math
\mu\le4n/\sqrt{k}+3,\qquad
\mathrm{Var}_P X\le10n/\sqrt{k}.
```

**(2)**

Indeed, $`n/\sqrt{k}\ge20`$ and $`n/(n-1)\le2`$.

## 3. The shift under sorting

Couple the original and sorted permutations and write their band counts as $`X_0,X_1`$. Denote the selected positions by $`I_1<\cdots<I_k`$ and their original values in increasing order by $`J_1<\cdots<J_k`$. These are independent uniform $`k`$-subsets of $`[n]`$: given the positions, the set of their original values is uniform. After sorting, the selected points are $`(I_j,J_j)`$.

Here is a direct bound on their displacement. For $`1\le m<n`$, let $`A_m`$ and $`B_m`$ count elements of the two subsets at most $`m`$. Exactly $`|A_m-B_m|`$ of the sorted matches cross the cut between $`m`$ and $`m+1`$, because the indices whose endpoints are on each left side are two prefixes of $`[k]`$. Counting crossings gives

```math
\sum_{j=1}^k |I_j-J_j|=\sum_{m=1}^{n-1}|A_m-B_m|.
```

The two counts are independent hypergeometric random variables with variance $`k(n-k)m(n-m)/(n^2(n-1))`$. By Cauchy–Schwarz and $`\sum_{m=1}^{n-1}m(n-m)=n(n^2-1)/6`$,

```math
\begin{aligned}
\mathbb E\sum_j |I_j-J_j|
&\le\sqrt{(n-1)\sum_{m=1}^{n-1}\mathbb E(A_m-B_m)^2}\\
&=\sqrt{\frac{k(n-k)(n^2-1)}{3n}}\\
&\le n\sqrt{k/3}.
\end{aligned}
```

**(3)**

Let $`U`$ be the number of selected points in the band before sorting and $`V`$ the number outside it after sorting. By independence of the original permutation and the chosen positions, $`\mathbb EU=k\mu/n`$. By (3), for $`w>0`$, $`\mathbb EV\le n\sqrt{k/3}/w`$. Unselected points are unchanged, so exactly

```math
X_1-X_0=k-U-V,\qquad |X_1-X_0|\le k.
```

**(4)**

For the band in (2), $`\mathbb EU/k\le4/\sqrt k+3/n\le0.2075`$, and $`\mathbb EV/k\le1/(2\sqrt3)`$. Their sum is less than $`1/2`$. Hence

```math
\Delta=\mathbb E_Q X-\mathbb E_P X\ge k/2.
```

**(5)**

## 4. A quantitative obstruction to the weak law

From (2) and (4),

```math
\mathbb E_Q(X-\mu)^2\le2\mathrm{Var}_P X+2k^2
\le20n/\sqrt k+2k^2.
```

For any real statistic $`Y`$, Cauchy–Schwarz with weights $`|Q(\pi)-P(\pi)|`$, followed by $`|Q-P|\le Q+P`$, gives

```math
|\mathbb E_QY-\mathbb E_PY|^2
\le2\delta\left(\mathbb E_PY^2+\mathbb E_QY^2\right).
```

With $`Y=X-\mu`$, (5) therefore implies the finite-$`n`$ estimate

```math
\boxed{\displaystyle \delta\ge\frac{1}{16+240n/k^{5/2}}}\qquad(n\ge k\ge400).
```

**(6)**

An alternative truncation yields a stronger bound in some regimes. Let $`\sigma=\sqrt{10n/\sqrt k}`$, $`R=k+2\sigma`$, and $`h(y)=\max(-R,\min(y,R))`$. On the event $`|X_0-\mu|\le2\sigma`$, both centered counts lie in $`[-R,R]`$. Its complement has probability at most $`1/4`$ by (2). Because $`h`$ is monotone and 1-Lipschitz, the loss of increment due to truncation is at most $`k`$ on that complement. Thus

```math
2R\delta\ge\mathbb E_Qh(X-\mu)-\mathbb E_Ph(X-\mu)\ge\Delta-k/4\ge k/4,
```

and

```math
\boxed{\displaystyle \delta\ge\frac{1}{8+16\sqrt{10n/k^{5/2}}}}.
```

**(7)**

If $`k_n`$ is not $`o(n^{2/5})`$, some infinite subsequence satisfies $`k_n\ge c n^{2/5}`$ for a constant $`c>0`$. Eventually $`k_n\ge400`$ on this subsequence and (6) is bounded below by $`1/(16+240c^{-5/2})>0`$. Consequently $`\delta`$ cannot tend to zero. Pinsky's sufficiency [1, Theorem 1(i), Corollary 1(i)] completes the first equivalence in the theorem.

## 5. Complete separation above the threshold

Suppose $`\rho=k^{5/2}/n\to\infty`$. Choose $`a=\min(\sqrt\rho,k^{1/4})`$ and redefine the band using $`w=\lceil an/\sqrt k\rceil`$. Then $`a\to\infty`$, $`a/\sqrt k\to0`$, and $`a/\rho\to0`$. By (1),

```math
\frac{\mathrm{Var}_P X}{k^2}\le 4a/\rho+6/k^2=:v\longrightarrow0.
```

Equations (3) and (4) also yield

```math
\frac{\mathbb EU}{k}\le2a/\sqrt k+3/n,\qquad
\frac{\mathbb EV}{k}\le1/(\sqrt3\,a).
```

Consider $`D=\{X-\mu>k/2\}`$. Chebyshev gives $`P(D)\le4v`$. If $`|X_0-\mu|<k/4`$ and $`U+V<k/4`$, then (4) implies $`X_1-\mu>k/2`$. Hence by Chebyshev and Markov,

```math
Q(D^c)\le16v+4\left(2a/\sqrt k+3/n+1/(\sqrt3\,a)\right)\longrightarrow0.
```

It follows that $`\delta\ge Q(D)-P(D)\to1`$. Since $`\rho\to\infty`$ is equivalent to $`k/n^{2/5}\to\infty`$, Section 1 proves the supercritical implication.

Conversely, if $`k/n^{2/5}`$ does not tend to infinity, a subsequence has a finite limiting ratio $`r\ge0`$. When $`r=0`$, Pinsky's sufficiency gives $`\delta\to0`$ there. When $`0<r<\infty`$, Pinsky [1, Theorem 1(ii)] implies $`\mathbb E_P L^2\le M`$ eventually on that subsequence, for some finite $`M`$. Since $`\mathbb E_P L=1`$,

```math
\frac12\le \mathbb E_P[L\mathbf{1}_{\{L\ge1/2\}}]
\le\sqrt{M P(L\ge1/2)}.
```

Thus $`1-\delta=\mathbb E_P\min(1,L)\ge1/(8M)>0`$. Neither case allows $`\delta\to1`$ on the original sequence. This proves the second equivalence.

In particular, if $`0<c\le k/n^{2/5}\le C<\infty`$ eventually, (7) and [1, Theorem 1(ii)] bound $`\delta`$ away from both zero and one. These estimates do not identify a critical limit.

## References and scope

1. R. G. Pinsky, *Law of large numbers for increasing subsequences of random permutations*, Random Structures & Algorithms 29 (2006), 277–295. [Preprint v2](https://arxiv.org/abs/math/0407353v2).
2. R. G. Pinsky, *When the law of large numbers fails for increasing subsequences of random permutations*, Annals of Probability 35 (2007), 758–772. [DOI](https://doi.org/10.1214/009117906000000728). The earlier failure condition is that $`k_n/n^{4/9}`$ has infinite limsup.
3. A. Ottolini and S. Starr, *Pal's permanent conjecture: proof for block-uniform matrices*, [arXiv:2605.25274v3](https://arxiv.org/abs/2605.25274v3), 22 September 2026, p. 5 after Lemma 2.3, discusses the unmatched sufficient and necessary conditions.
4. R. G. Pinsky, *Detecting tampering in a random hypercube*, Electronic Journal of Probability 18 (2013), no. 28. [DOI](https://doi.org/10.1214/EJP.v18-2290). Example 1.7 (Example 2 in the [preprint](https://arxiv.org/abs/1201.3555)) reports complete separation for fixed exponent greater than $`4/9`$. Section 5 above covers every diverging ratio to $`n^{2/5}`$, including arbitrarily slow divergence.

The sorting model, likelihood-ratio criterion, known sufficiency and critical second-moment estimate are credited to Pinsky. The diagonal-band test and its quantitative bounds are the proposed contribution of this AI-assisted note. The proof has undergone internal checks, not external peer review. Earlier equivalent results may exist; corrections and references are welcome. No assertion of global priority is made beyond this dated public record.

## License

The original text of this note is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), only to the extent the licensor can grant rights. Third-party works and mathematical facts are excluded. See [repository license scope](../LICENSE.md).
