# Bounds for the four-slope sum–difference constant

Xin Xu (Carnegie Mellon University; Eragon) · 22 December 2026

**Theorem 1.1** (verified in Lean 4). $C_{3c} \ge 1.699226404943128$.

There are integer graphs with distinct differences and arbitrarily large
$N$ for which the number of differences is at least $N^{1.699226404943128}$,
where $N$ is the largest of the four projection sizes for $x, y, x+y, x+2y$.
Here $C_{3c} = \mathrm{SD}(\{0,1,2,\infty\};-1)$ is the constant of
[problem 3c](https://teorth.github.io/optimizationproblems/constants/3c.html)
in Tao's optimization-constants repository.

[Paper (PDF)](paper/c3c.pdf) · [Supplement (PDF)](paper/c3c_supp.pdf) · [Lean formalization](lean/README.md) · [Numerical checks](certificates/README.md)

Write $D = H(X-Y)$ and let $M$ be the largest of the four test entropies.

- **Theorem 1.2** (Lean) quantifies the non-attainment in Bronder's Theorem 5.2.
  For finitely supported integer or real laws with $n = |\mathrm{supp}(X-Y)| \ge 2$, we have
  $(4 + 1/(125000\log_2 n))\,D \le 7M$. When $D>M$, the amplified rate is at most
  $7/(4 + 1/(125000\log_2 n))$. See `C3c.General.theorem_1_2_a`,
  `C3c.General.theorem_1_2_ratio` and `C3c.General.theorem_1_2_b` for integer laws, and
  `C3c.General.theorem_1_2_a_real`, `C3c.General.theorem_1_2_ratio_real` and
  `C3c.General.theorem_1_2_b_real` for real laws.
- **Theorem 1.3(a)** (Lean): the bound $292/171$ for integer laws satisfying the residue and near-Gaussian quotient hypotheses (A1) and (A2).
- **Theorem 1.3(b)** (Lean): for residue laws in three classes, upper bounds
  1.702978620110, 1.727607151844 and 1.734435464403 on the rates of the
  concrete lift-and-hash constructions (`C3c.LayerR.Assembly.binary_rate`,
  `product_rate`, `excess_rate`). These rate bounds are non-strict ($\le$). They
  apply when the residue group is $\prod_{j<m}\mathbb{Z}/q_j$, one residue
  coordinate for each of the $m$ Gaussian coordinates. Cells whose test entropy
  per letter tends to 0 are not covered. The same constants are strict upper
  bounds ($<$) on the amplified rates of the lifted profiles
  (`C3c.Classes.binary_bound`, `product_bound`, `excess_bound`).
  **Proposition 8.1** (Lean): the construction of Theorem 1.1 lies in these classes.
- **Corollary 10.5** (Lean, `C3c.General.corollary_10_5` and `C3c.General.corollary_10_5_real`).
  For a finite integer or real graph with at least two distinct differences,
  the number of differences is at most $2^{-1/500000}N^{7/4}$, with $N$ as in Theorem 1.1.

These upper bounds concern the stated laws, profiles and constructions. The unrestricted
upper bound remains $7/4$.

## Repository

- `paper/` — the article and supplement, PDF and TeX.
- `lean/` — the Lean 4 / Mathlib formalization; build instructions and the
  theorem-to-declaration table are in [lean/README.md](lean/README.md).
- `certificates/` — numerical data and two independent Python
  standard-library checks.

The paper's Provenance section describes how the results were obtained.
Licensed under [Apache 2.0](LICENSE).
