# Sorted projections of four and five points

**Candidate theorem.** For every integer $`k\ge 3`$, $`m_k(4)=m_k(5)=3k-2`$. Here $`m_k(n)`$ is the shortest list of directions separating all real multisets of size $`n`$ in $`\mathbb R^k`$.

Choose one list before seeing the points. Each direction has a label and reports a sorted list of scalar projections. Point identities do not carry across lists. Repetitions and ties are allowed. Almost every list of the stated length works for **all** inputs of both sizes simultaneously, with respect to Lebesgue measure or product surface measure for unit directions.

Read the [nine-page proof](proof.pdf) or its [LaTeX source](proof.tex). Sections 2–7 treat four points and the five-point case in dimensions at least four. Section 8 gives the finite calculation for five points in dimension three.

## What changes

- [Dym et al., Theorems 4–5](https://arxiv.org/abs/2510.22186v3) give full-spark sufficiency at $`n(k-1)+1`$ and the hypercube obstruction. See also [Lester and Sørensen, Lemmas 2.5–2.6](https://arxiv.org/abs/2611.06470v4). The obstruction rules out **every** list of length at most $`3k-3`$ for both sizes.
- This note proposes the matching generic upper bounds. It makes no assertion for every full-spark list at this length, prescribed curves, or larger sets. In fact, Lester and Sørensen, Theorem 1.2(b), already imply that at least $`3k-1`$ directions are needed for six points; their Remark A.3 gives failing full-spark lists. This is not an extension to six points. In the plane the two minima are 4 and 5, respectively.
- Earlier public candidate proofs for triples give $`2k`$ generic directions and, for $`k\ge3`$, $`2k+1`$ generic moment-curve nodes. See references 3–5 in the proof. No three-point novelty is claimed.

## Reproduce the finite check

Use a C++17 compiler with assertions enabled and 64-bit long long. From this directory run

```sh
g++ -std=c++17 -O3 check.cpp -o check
./check > actual.txt
cmp expected.txt actual.txt
```

A successful comparison is silent. The final counts are 0, 831 and 34,835 for sizes 3, 4 and 5, with zero rank failures. Size four retains redundant representatives. Size five uses one representative per orbit. Modular rank witnesses certify nonzero polynomial minors for generic lists. The numerical specialization need not work for every ordering. The checker does not verify the analytic dimension counts.

A standalone explanation of the three-dimensional computational certificate is in [NOTE.md](NOTE.md).

To rebuild the PDF, run `pdflatex -halt-on-error proof.tex` twice with the packages listed in the source.

## Review and reuse

AI systems including OpenAI ChatGPT (Codex) assisted with mathematical development, code, review, literature searches and writing. Checks were internal only. The note has no external peer review, formal verification or priority claim.

LBF is the repository maintainer/licensor, not a claim of academic authorship. [License terms](LICENSE.md) cover only original contributions to the extent rights can be granted. Original checker code uses MIT; original documentation and data use CC BY 4.0. Linked third-party works are excluded.
