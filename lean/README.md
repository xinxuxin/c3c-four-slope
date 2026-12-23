# Lean 4 formalization

A standalone Lake project. The toolchain is pinned in `lean-toolchain`
(Lean 4.37.1) and Mathlib is pinned to tag `v4.37.1` in `lakefile.toml`
and `lake-manifest.json`.

```sh
cd lean
lake exe cache get
lake build
```

The proofs listed below depend only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. The only proof placeholder
is in the Palomar statement in `Challenge.lean`. Its proof is in `Solution.lean`.

| Paper | Lean |
|---|---|
| Theorem 1.1(a), self-contained statement for the Palomar registry | `C3c.lower_bound_sets` (`Challenge.lean`, proved in `Solution.lean`) |
| Theorem 1.1 (lower bound, set and entropy versions) | `C3c.Lower.theorem_1_1` |
| Theorem 1.2(a) (support-dependent upper bound and ratio), integer laws | `C3c.General.theorem_1_2_a`, `C3c.General.theorem_1_2_ratio` |
| Theorem 1.2(a), real laws | `C3c.General.theorem_1_2_a_real`, `C3c.General.theorem_1_2_ratio_real` |
| Theorem 1.2(b) (amplified rate), integer laws | `C3c.General.theorem_1_2_b` |
| Theorem 1.2(b), real laws | `C3c.General.theorem_1_2_b_real` |
| Theorem 1.3(a) (292/171 under (A1), (A2)) | `Cond292.theoremA`, `Cond292.theoremB`, `Cond292.coverage` |
| Theorem 1.3(b), rates of concrete constructions (non-strict `r ≤ C`; residue group `∏_{j<m} ℤ/q_j`, one residue coordinate per Gaussian coordinate; cells with test entropy per letter tending to 0 not covered) | `C3c.LayerR.Assembly.binary_rate`, `C3c.LayerR.Assembly.product_rate`, `C3c.LayerR.Assembly.excess_rate` |
| Theorem 1.3(b), class hypotheses for the full lattice; rates exist | `C3c.LayerR.Assembly.top_classes`, `C3c.LayerR.Assembly.ProductFamily.of_top`, `C3c.LayerR.Assembly.Lift.exists_broadRate` |
| Theorem 1.3(b)(i)–(iii), lifted profiles (strict `Φ(P') < C`) | `C3c.Classes.binary_bound`, `C3c.Classes.product_bound`, `C3c.Classes.excess_bound` |
| Proposition 8.1 (the construction lies in the three classes) | `C3c.Classes.proposition_8_1`, `C3c.Classes.proposition_8_1_lower` |
| Corollary 10.5 (set bound), sets of integers | `C3c.General.corollary_10_5` |
| Corollary 10.5, sets of real numbers | `C3c.General.corollary_10_5_real` |

The paper extends Theorem 1.2 and Corollary 10.5 to torsion-free abelian groups.
In Lean they are proved for `ℤ` and for `ℝ`, but not for a general torsion-free group.

To print the axioms of a declaration:

```lean
import Solution
#print axioms C3c.lower_bound_sets
```
