module

public import C3c.LayerR.R3.Projection
import Mathlib.Tactic.FinCases

/-! A circular complex residual pair. Its real covariance has the same
variances for all real forms. Discarding the imaginary part of the
cross covariance can only increase the joint determinant. -/

@[expose] public section

noncomputable section
namespace C3c.LayerR.R3
open C3c.Classes Matrix Submodule
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma unit_form (A B : Unit → E) (x y : ℝ) :
    vol (form A B x y) =
      x^2 * ‖A ()‖^2 + y^2 * ‖B ()‖^2 + 2*x*y*(⟪A (), B ()⟫_ℂ).re := by
  rw [vol_unit]
  have ht : ⟪B (), A ()⟫_ℂ = conj ⟪A (), B ()⟫_ℂ := (inner_conj_symm _ _).symm
  rw [@norm_sq_eq_re_inner ℂ]
  simp only [form, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  have hr : (⟪B (), A ()⟫_ℂ).re = (⟪A (), B ()⟫_ℂ).re := by rw [ht, Complex.conj_re]
  simp [inner_self_eq_norm_sq_to_K, pow_two, hr]
  ring

lemma unit_joint (A B : Unit → E) :
    vol (Sum.elim A B) ≤ ‖A ()‖^2 * ‖B ()‖^2 - (⟪A (), B ()⟫_ℂ).re^2 := by
  let e : Fin 2 ≃ Unit ⊕ Unit :=
    { toFun := ![.inl (), .inr ()]
      invFun := Sum.elim (fun _ => 0) (fun _ => 1)
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by rintro (⟨⟩|⟨⟩) <;> rfl }
  let X := Sum.elim A B ∘ e
  let z := ⟪A (), B ()⟫_ℂ
  have he : (gram ℂ X).det = ((‖A ()‖^2 * ‖B ()‖^2 - Complex.normSq z : ℝ) : ℂ) := by
    rw [det_fin_two]
    change ⟪A (), A ()⟫_ℂ * ⟪B (), B ()⟫_ℂ - z * ⟪B (), A ()⟫_ℂ = _
    rw [show ⟪B (), A ()⟫_ℂ = conj z from (inner_conj_symm _ _).symm, Complex.mul_conj,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp
  have hn := (posSemidef_gram ℂ X).det_nonneg
  rw [he, Complex.nonneg_iff, Complex.ofReal_re] at hn
  rw [← vol_reindex _ e]
  change ‖(gram ℂ X).det‖ ≤ _
  rw [he, Complex.norm_real, Real.norm_of_nonneg hn.1]
  unfold z
  rw [Complex.normSq_apply]
  nlinarith

lemma half_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    log₂ x/2 ≤ log₂ y/2 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.log_le_log hx h) h₂.le) (by norm_num)

lemma scalar_reduction {w : Weights} (hw : w.admissible) {A B : Unit → E}
    (h : LinearIndependent ℂ (Sum.elim A B)) :
    ∃ u v : ℝ, u^2 + v^2 < 1 ∧ w.L (gProfile A B) ≤ w.L (gaussian u v) := by
  let t := (‖A ()‖^2 + ‖B ()‖^2)/2
  let u := (‖A ()‖^2 - ‖B ()‖^2)/(2*t)
  let v := -(⟪A (), B ()⟫_ℂ).re/t
  have ht : 0 < t := by
    have ha : A () ≠ 0 := h.ne_zero (Sum.inl () : Unit ⊕ Unit)
    unfold t
    positivity
  have ha : ‖A ()‖^2 = t*(1+u) := by
    unfold u
    field_simp
    unfold t
    ring
  have hb : ‖B ()‖^2 = t*(1-u) := by
    unfold u
    field_simp
    unfold t
    ring
  have hz : (⟪A (), B ()⟫_ℂ).re = -t*v := by
    unfold v
    field_simp
  have hj : vol (Sum.elim A B) ≤ t^2 * (1-u^2-v^2) := by
    apply (unit_joint A B).trans_eq
    rw [ha,hb,hz]
    ring
  have hp := vol_pos.mpr h
  have hd := pos_of_mul_pos_right (hp.trans_le hj) (sq_nonneg t)
  refine ⟨u,v,by linarith only [hd],?_⟩
  have hf (x y z : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0)
      (he : x^2*(1+u) + y^2*(1-u) - 2*x*y*v = z) :
      log₂ (vol (form A B x y))/2 = log₂ t/2 + log₂ z/2 := by
    have he' : vol (form A B x y) = t*z := by
      rw [unit_form, ha, hb, hz, ← he]
      ring
    have hpos := vol_pos.mpr (form_indep h hxy)
    rw [he'] at hpos ⊢
    exact half_mul ht (pos_of_mul_pos_right hpos ht.le)
  have hlog := half_mono hp hj
  rw [half_mul (pow_pos ht 2) hd, pow_two t, half_mul ht ht] at hlog
  simp only [Weights.L, gProfile, gaussian]
  rw [hf 1 0 (1+u) (by norm_num) (by ring), hf 0 1 (1-u) (by norm_num) (by ring),
    hf 1 1 (2-2*v) (by norm_num) (by ring), hf 1 (-1) (2+2*v) (by norm_num) (by ring),
    hf 1 (-2) (5-3*u+4*v) (by norm_num) (by ring)]
  linarith only [mul_le_mul_of_nonneg_left hlog hw.1.le,
    congrArg (· * (log₂ t/2)) hw.2.2.2.2.2]

end C3c.LayerR.R3
