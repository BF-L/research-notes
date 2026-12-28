# Inverse Kazhdan-Lusztig coefficients of Dowling geometries
AI-assisted candidate research note responding to [Ferroni and Larson, Problem 5.1](https://arxiv.org/abs/2605.04043v1).

We propose a sign-free counting model for every coefficient of the ordinary inverse Kazhdan–Lusztig polynomial of a Dowling geometry of arbitrary rank over a finite group. The model combines a prescribed-minimum rooted ternary hypertree, an ordered list of remaining rooted hypertrees, and group markings.

- [Candidate proof (PDF)](Dowling-IKL.pdf) and [TeX source](Dowling-IKL.tex).
- This is not an equivariant result or a claim of first nonnegativity. No assertion of global priority or external peer review. Independent criticism and corrections are welcome.
- Maintained by LBF; AI-assisted research, with no claim of human academic authorship. See [LICENSE.md](LICENSE.md) for the split MIT/CC BY 4.0 terms.

Run sh replay.sh from this directory with Python 3.9+ (standard library),
sha256sum and diff. verify.py and run.log are the original files.
The script compares all coefficients for 190 pairs, n=0..18 and q=1..n+1.
Only q=1 and q=2 are printed. The shell wrapper checks the rank-five
group-order-six counts by flat types and the two coefficient routes.

P uses palindromicity of the Z-polynomial with the degree condition.
Q inverts in the opposite convolution order from the paper. trees uses
the explicit block coefficient and the block containing label one.
The two tests share the Dowling setting. They do not replace the proof.
The separate historical reviews of actual flat posets and explicit objects
are not included or rerun. To rebuild the paper, copy Dowling-IKL.tex
to an empty folder and run pdflatex -no-shell-escape Dowling-IKL.tex twice.
