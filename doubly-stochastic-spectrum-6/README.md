# A doubly stochastic spectrum of order six with no symmetric nonnegative realization

[Sen Cao, Remark 3.3](https://arxiv.org/html/2612.07048v1#S3) asks whether a doubly stochastic matrix of order six can have a real spectrum that no symmetric entrywise nonnegative matrix realizes. **Yes.** The obstruction is the sign of the determinant once the first and third power sums vanish.

Write $`\mathrm{RDIEP}_n`$ for the real spectra of doubly stochastic matrices and $`\mathrm{SNIEP}_n`$ for the spectra of real symmetric nonnegative matrices of order $`n`$. Spectra include multiplicities. The symmetric realization in the latter class need not have prescribed row or column sums.

## A rational witness

Divide the following integer matrix $`A`$ by 22. This smaller-denominator witness replaces the original denominator-278 example as the primary certificate. The [original version remains available in the Git history](https://github.com/BF-L/research-notes/tree/c7632c4609152498a6518d38dc2a0c2ac27acc9e/doubly-stochastic-spectrum-6). We do not claim that 22 is the smallest possible denominator.

~~~text
 0  5  0  0 17  0
 9  0  3  0  0 10
 0  0  0 22  0  0
 3  0 14  0  5  0
10  0  0  0  0 12
 0 17  5  0  0  0
~~~

All entries are nonnegative and every row and column sums to 22. Before normalization the characteristic polynomial is

```math
\begin{aligned}
P(x)=\det(xI-A)={}&x^6-693x^4+108678x^2\\
&-167640x+47432.
\end{aligned}
```

| $`x`$ | $`P(x)`$ |
| ---: | ---: |
| -22 | 7376160 |
| -19 | -801222 |
| 0 | 47432 |
| 1 | -12222 |
| 3 | 467210 |
| 18 | -6494560 |
| 23 | 7788450 |

The signs alternate strictly, so each of the six consecutive open intervals contains a root. The degree forces six distinct real roots. The row sums give the root 22 in the last interval. Newton's identities applied to the vanishing coefficients of degrees five and three give $`\mathrm{tr}A=\mathrm{tr}(A^3)=0`$. Also $`\det A=P(0)>0`$.

The matrix can also be written as a convex combination of four permutation matrices: with row-to-column permutations `214563`, `514362`, `534162`, and `564312`, the respective numerator weights are 5, 4, 3, and 10. This gives a compact construction with 13 nonzero entries.

## Why no symmetric realization exists

**Lemma.** A symmetric nonnegative matrix $`S`$ of order six with $`\mathrm{tr} S=\mathrm{tr}(S^3)=0`$ has nonpositive determinant.

**Proof.** The diagonal vanishes by nonnegativity. Join distinct vertices $`i,j`$ if $`S_{ij}>0`$. Let $`T`$ be the set of strictly increasing triples of vertices (i.e., `1 <= i < j < k <= 6`). Since

```math
0=\mathrm{tr}(S^3)=6\sum_{(i,j,k)\in T}S_{ij}S_{jk}S_{ki},
```

the graph contains no triangle. The classical Ramsey fact $`R(3,3)=6`$ gives three independent vertices. Indeed, a vertex has at least three neighbors or at least three nonneighbors among the other five vertices. Three neighbors are independent. Among three nonneighbors some pair is nonadjacent, and that pair together with the chosen vertex is independent.

Simultaneously permute rows and columns to place this independent triple first. Then

```math
S=\begin{pmatrix}0&B\\B^{\mathsf T}&C\end{pmatrix}
```

with blocks of order three. Exchanging the two groups of three columns has sign $`(-1)^9=-1`$ and gives a block triangular matrix with diagonal blocks $`B`$ and $`B^{\mathsf T}`$. Thus $`\det S=-(\det B)^2\le 0`$. This proves the lemma.

If a symmetric nonnegative matrix realized the spectrum of $`A/22`$, multiplying that matrix by 22 would give such an $`S`$ with the spectrum of $`A`$. The traces of their first and third powers agree, but the lemma contradicts $`\det S=\det A>0`$. Hence the spectrum of $`A/22`$ lies in $`\mathrm{RDIEP}_6\setminus\mathrm{SNIEP}_6`$.

## Dimension classification and prior work

Cao's Theorem 1.1 separates the real and symmetric **doubly stochastic** problems for all orders at least four. As Cao explains in Remark 3.3, the order-six example $`D_4\oplus E_2`$ there does admit a symmetric nonnegative realization. The stronger separation in Cao's Theorem 1.2 covers order five and all orders at least seven.

The earlier real versus symmetric nonnegative separations [2, 3] allow unrestricted row and column sums. For orders at most four, Loewy and London's equality of the real and symmetric nonnegative spectral classes, cited in [1], implies inclusion for doubly stochastic real spectra. Combining these facts with the witness above gives

```math
\mathrm{RDIEP}_n\not\subseteq\mathrm{SNIEP}_n
\quad\Longleftrightarrow\quad n\ge 5.
```

## Reproduce the certificate

From this directory run [check_six.py](check_six.py) with Python 3.8 or later. It uses only standard-library integer arithmetic.

~~~sh
python3 check_six.py
~~~

The checker computes the characteristic coefficients by Newton's identities, then evaluates determinants by permutation expansion. It checks the margins, the two traces, the positive determinant, the root 22 and the seven evaluations above. It prints the table followed by

~~~text
PASS: margins, polynomial, six intervals, root 22, traces and determinant
~~~

The graph argument is proved above and requires no numerical approximation.

## References

1. Sen Cao, [The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n ≥ 4](https://arxiv.org/abs/2612.07048v1), Theorems 1.1–1.2 and Remark 3.3.
2. C. R. Johnson, T. J. Laffey and R. Loewy, [The real and the symmetric nonnegative inverse eigenvalue problems are different](https://doi.org/10.1090/S0002-9939-96-03587-3), Proc. Amer. Math. Soc. 124 (1996), 3647–3651.
3. P. D. Egleston, T. D. Lenker and S. K. Narayan, The nonnegative inverse eigenvalue problem, Linear Algebra Appl. 379 (2004), 475–490, Section 3.2.

## Status and reuse

AI-assisted exploratory result, maintained and curated by LBF (BF-L). The construction, proof and checker received AI-assisted internal review. No external peer review or independent human proof is claimed. A limited search found no direct prior order-six witness. No claim of global priority or academic authorship is made. Corrections and earlier references are welcome.

See [license terms](LICENSE.md) for MIT code and CC BY 4.0 documentation and data.
