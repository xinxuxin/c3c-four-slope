module

public import C3c.LayerR.R2.Continuity
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Normalization and continuity of entropy for unnormalized densities. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 Filter Topology Real MeasureTheory
open scoped Classical

variable {E : Type} [MeasureSpace E]

def entropy (f : E → ℝ) : ℝ :=
  (∫ z, term (f z)) / (∫ z, f z) + log₂ (∫ z, f z)

lemma term_mul (x y : ℝ) : term (x*y) = x * term y + term x * y := by
  by_cases hx : x = 0
  · simp [term, hx]
  by_cases hy : y = 0
  · simp [term, hy]
  unfold term
  rw [log_mul hx hy]
  ring

lemma term_bound {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (C : ℝ) (hc : y ≤ C) :
    ‖term x‖ ≤ (C*y + 2*√y) / log 2 := by
  rw [norm_eq_abs, term, abs_div, abs_neg, abs_of_pos (log_pos (by norm_num : (1:ℝ)<2))]
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<2)).le
  have hn := hx.trans hy
  have hp := hn.trans hc
  by_cases h : x = 0
  · rw [h, zero_mul, abs_zero]
    positivity
  have hx' := hx.lt_of_ne (Ne.symm h)
  apply abs_le.mpr
  constructor
  · have hs := sqrt_pos.mpr hx'
    have hl := log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [log_inv, log_sqrt hx] at hl
    have he := mul_le_mul_of_nonneg_left hl hx
    rw [mul_sub, mul_one, show x * (√x)⁻¹ = √x by
      rw [← div_eq_mul_inv, div_eq_iff hs.ne', ← sq, sq_sqrt hx]] at he
    linarith only [he, hx, mul_nonneg hp hn, sqrt_le_sqrt hy]
  · have hl := log_le_sub_one_of_pos hx'
    exact (mul_le_mul_of_nonneg_left (hl.trans (by linarith : x-1 ≤ y)) hx).trans
      ((mul_le_mul_of_nonneg_right (hy.trans hc) hn).trans (by linarith [sqrt_nonneg y]))

lemma entropy_tendsto {u : ℕ → E → ℝ} {f g : E → ℝ} {C : ℝ}
    (hu : ∀ n, Measurable (u n)) (hn : ∀ n z, 0 ≤ u n z) (hb : ∀ n z, u n z ≤ g z)
    (hc : ∀ z, g z ≤ C) (hg : Integrable g) (hs : Integrable (fun z => √(g z)))
    (ht : ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (f z))) (hp : 0 < ∫ z, f z) :
    Tendsto (fun n => entropy (u n)) atTop (𝓝 (entropy f)) := by
  have h := tendsto_integral_of_dominated_convergence (F := u) (f := f) g
    (fun n => (hu n).aestronglyMeasurable) hg
    (fun n => ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hn n z)]; exact hb n z)
    (ae_of_all _ ht)
  have ct : Continuous term := continuous_mul_log.neg.div_const _
  have h' := tendsto_integral_of_dominated_convergence (F := fun n z => term (u n z))
    (f := fun z => term (f z)) (fun z => (C*g z + 2*√(g z)) / log 2)
    (fun n => (ct.measurable.comp (hu n)).aestronglyMeasurable)
    (((hg.const_mul C).add (hs.const_mul 2)).div_const _)
    (fun n => ae_of_all _ fun z => term_bound (hn n z) (hb n z) _ (hc z))
    (ae_of_all _ fun z => (ct.tendsto _).comp (ht z))
  exact (h'.div h hp.ne').add ((h.log hp.ne').div_const _)

lemma term_integrable {g : E → ℝ} {C : ℝ} (hm : Measurable g) (hn : ∀ z, 0 ≤ g z)
    (hc : ∀ z, g z ≤ C) (hg : Integrable g) (hs : Integrable (fun z => √(g z))) :
    Integrable (fun z => term (g z)) := by
  have ct : Continuous term := continuous_mul_log.neg.div_const _
  exact (((hg.const_mul C).add (hs.const_mul 2)).div_const (log 2)).mono'
    (ct.measurable.comp hm).aestronglyMeasurable
    (ae_of_all _ fun z => term_bound (hn z) le_rfl _ (hc z))

lemma entropy_const_mul {f : E → ℝ} {c : ℝ} (hc : 0 < c) (hf : 0 < ∫ x, f x)
    (ht : Integrable (fun z => term (f z))) :
    entropy (fun z => c * f z) = entropy f := by
  have hi : Integrable f := .of_integral_ne_zero hf.ne'
  unfold entropy
  simp_rw [term_mul]
  rw [integral_add (ht.const_mul c) (hi.const_mul (term c)), integral_const_mul,
    integral_const_mul, integral_const_mul, log₂, log_mul hc.ne' hf.ne']
  unfold term log₂
  field_simp
  ring

end C3c.LayerR.Assembly
