module

public import C3c.LayerR.Assembly.Bounds

/-! Theorem 1.3(b), Layer R. D8 takes the block limit last.

Scope of the three theorems:

* The conclusions here are non-strict, `r ≤ C`. Layer P (`Classes.binary_bound`,
  `product_bound`, `excess_bound`) proves the strict inequality `rate < C` for a
  single limiting profile. Strictness is not claimed for limits of rates.
* `Restricted` requires a constant `δ > 0` with normalized test entropy
  `test ≥ δ` eventually. Degenerate cells whose test entropy per letter tends
  to 0 are therefore not covered. No bound is asserted for their ratios out/test.

The class conditions concern effective residues. `top_classes` in `TopClass`
identifies them with D9 when Λ = ⊤, and `Lift.exists_broadRate` in `Existence`
shows that the rate hypotheses are satisfiable. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes Filter Topology

theorem binary_rate (b : ℕ → Lift) (h : ∀ i, (b i).binaryClass)
    (x : ℕ → ℝ) (hx : ∀ i, BroadRate (b i).tables (x i))
    {r : ℝ} (hr : Tendsto x atTop (𝓝 r)) : r ≤ 1.702978620110 := by
  apply block_limit hr
  intro i
  exact (R3.limit_of_negative binary_weights.1 ((b i).binary_negative (h i))
    ((b i).realizes.limit (hx i))).trans binary_weights.2.le

theorem product_rate (F : ℕ → Family) (h : ∀ i, ∃ a ≤ 0, ProductFamily (F i) a)
    (x : ℕ → ℝ) (hx : ∀ i, BroadRate (F i) (x i))
    {r : ℝ} (hr : Tendsto x atTop (𝓝 r)) : r ≤ 1.727607151844 := by
  apply block_limit hr
  intro i
  obtain ⟨_,ha,hF⟩ := h i
  obtain ⟨P,hP,hc⟩ := hF.negative ha
  exact (R3.limit_of_negative product_weights.1 hc (hP.limit (hx i))).trans product_weights.2.le

theorem excess_rate (b : ℕ → Lift) (h : ∀ i, (b i).excessClass)
    (x : ℕ → ℝ) (hx : ∀ i, BroadRate (b i).tables (x i))
    {r : ℝ} (hr : Tendsto x atTop (𝓝 r)) : r ≤ 1.734435464403 := by
  apply block_limit hr
  intro i
  exact (R3.limit_of_negative excess_weights.1 ((b i).excess_negative (h i))
    ((b i).realizes.limit (hx i))).trans_eq excess_weights.2

end C3c.LayerR.Assembly
