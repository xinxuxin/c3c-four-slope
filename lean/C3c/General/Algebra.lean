module

public import C3c.General.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace C3c.General

/-- G4. Avoid division by the error, which can vanish. -/
lemma quadratic {e w : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/250)
    (h : (1 - 16*e/9)*w ≤ 8/3*Real.sqrt (e*w) + 32/9*e) : w ≤ 16*e := by
  by_contra! hw
  have hpos : 0 < w := by linarith
  have hs : Real.sqrt (e*w) ≤ w/4 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  nlinarith

/-- G6. Take the first crossing on the segment from 0 to an arbitrary t. -/
lemma no_crossing (f : ℝ → ℝ) (hf : Continuous f) (hz : f 0 = 1)
    (step : ∀ t, 3/4 ≤ f (2*t) → 3/4 ≤ f t → 3/4 < f (2*t)) (t : ℝ) :
    3/4 < f t := by
  by_contra! ht
  let g := fun u : ℝ => f (u*t)
  have hg : Continuous g := hf.comp (continuous_id.mul continuous_const)
  have hzero : 3/4 < g 0 := by norm_num [g, hz]
  have hone : g 1 ≤ 3/4 := by simpa [g] using ht
  have hex : ∃ u ∈ Set.Icc (0:ℝ) 1, g u = 3/4 :=
    intermediate_value_Icc' zero_le_one hg.continuousOn ⟨hone,hzero.le⟩
  obtain ⟨u, ⟨hu, eq⟩, least⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hg (continuous_const (y := (3:ℝ)/4)))).exists_isLeast
      (show (Set.Icc (0:ℝ) 1 ∩ {u | g u = 3/4}).Nonempty from
        hex.imp fun _ h => h)
  change g u = 3/4 at eq
  have hp : 0 < u := lt_of_le_of_ne hu.1 (fun e => by rw [← e] at eq; linarith)
  have half : 3/4 ≤ g (u/2) := by
    by_contra! h
    obtain ⟨v,hv,ev⟩ := intermediate_value_Icc' (show 0 ≤ u/2 by positivity)
      hg.continuousOn (show (3:ℝ)/4 ∈ Set.Icc (g (u/2)) (g 0) from ⟨h.le,hzero.le⟩)
    have := least (show v ∈ Set.Icc (0:ℝ) 1 ∩ {u | g u = 3/4} from
      ⟨⟨hv.1, by linarith [hv.2, hu.2]⟩,ev⟩)
    linarith [hv.2]
  have h := step (u/2*t)
  rw [show 2 * (u/2*t) = u*t by ring] at h
  exact (h eq.ge half).ne eq.symm

/-- G8. A different integer pair can agree in at most one test. -/
lemma rows (s t a b : ℤ) (h : (s,t) ≠ (a,b)) :
    (5:ℝ) ≤ 2*(if s = a then 0 else 1) + 2*(if t = b then 0 else 1) +
      (if s+t = a+b then 0 else 1) + 2*(if s-t = a-b then 0 else 1) := by
  simp only [ne_eq, Prod.mk.injEq] at h
  split_ifs <;> norm_num <;> omega

end C3c.General
