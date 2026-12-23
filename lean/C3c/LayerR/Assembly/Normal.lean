module

public import C3c.LayerR.Assembly.Integral
public import C3c.LayerR.R3.Covariance

/-! Gaussian densities in precision coordinates. The absolute entropy of
the standard normal cancels out, so we only compute the determinant shift. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 Filter Topology Real MeasureTheory Matrix
open scoped Classical MatrixOrder

variable {ι : Type} [Fintype ι] {B : Matrix ι ι ℝ}

def normal (B : Matrix ι ι ℝ) (x : ι → ℝ) := exp (-(x ⬝ᵥ B *ᵥ x) / 2)

lemma normal_cont (B : Matrix ι ι ℝ) : Continuous (normal B) := by
  unfold normal
  simp only [mulVec, dotProduct]
  fun_prop

lemma normal_le (h : B.PosDef) (x : ι → ℝ) : normal B x ≤ 1 := by
  have hx : 0 ≤ x ⬝ᵥ B *ᵥ x := by simpa using h.posSemidef.dotProduct_mulVec_nonneg x
  exact exp_le_one_iff.mpr (by linarith)

variable [DecidableEq ι]

lemma change_normal (h : B.PosDef) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f (normal B x)) =
      (√B.det)⁻¹ * ∫ x : ι → ℝ, f (normal 1 x) := by
  obtain ⟨L,hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hL
  have hd : B.det = L.det ^ 2 := by rw [hL, det_mul, det_transpose, sq]
  have hn : L.det ≠ 0 := fun e => h.det_pos.ne' (by rw [hd,e]; norm_num)
  have he (x : ι → ℝ) : normal B x = normal 1 (L.mulVecLin x) := by
    simp only [normal, hL, one_mulVec, mulVecLin_apply, ← mulVec_mulVec,
      dotProduct_mulVec x Lᵀ, vecMul_transpose]
  simp_rw [he]
  have hm := L.mulVecLin.continuous_of_finiteDimensional.measurable
  rw [← integral_map hm.aemeasurable (show Continuous (fun x : ι → ℝ => f (normal 1 x)) from hf.comp (normal_cont 1)).aestronglyMeasurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, hd, sqrt_sq_eq_abs, abs_inv]

lemma standard_mass (ι : Type) [Fintype ι] [DecidableEq ι] {b : ℝ} (hb : 0 < b) :
    0 < ∫ x : ι → ℝ, exp (-b * (x ⬝ᵥ x)) := by
  have he (x : ι → ℝ) : exp (-b * (x ⬝ᵥ x)) = ∏ i, exp (-b * x i ^ 2) := by
    rw [dotProduct, Finset.mul_sum, exp_sum]
    simp only [sq]
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => exp (-b * t ^ 2)), integral_gaussian]
  positivity

lemma normal_mass (h : B.PosDef) : 0 < ∫ x, normal B x := by
  have he := change_normal h id continuous_id
  simp only [id_eq] at he
  rw [he]
  refine mul_pos (inv_pos.mpr (sqrt_pos.mpr h.det_pos)) ?_
  simpa only [normal, one_mulVec, neg_div, div_eq_mul_inv, one_mul, neg_mul, mul_neg,
    mul_comm] using standard_mass ι (show 0 < (1:ℝ)/2 by norm_num)

lemma normal_sqrt (h : B.PosDef) : Integrable (fun x => √(normal B x)) := by
  apply Integrable.of_integral_ne_zero
  rw [change_normal h _ continuous_sqrt]
  apply ne_of_gt
  refine mul_pos (inv_pos.mpr (sqrt_pos.mpr h.det_pos)) ?_
  have he (x : ι → ℝ) : √(normal 1 x) = exp (-(1/4:ℝ) * (x ⬝ᵥ x)) := by
    rw [normal, one_mulVec, sqrt_eq_iff_mul_self_eq (by positivity) (exp_pos _).le,
      ← exp_add]
    congr 1
    ring
  simp_rw [he]
  exact standard_mass ι (by norm_num)

lemma normal_term (h : B.PosDef) : Integrable (fun x => term (normal B x)) :=
  term_integrable (normal_cont B).measurable (fun _ => (exp_pos _).le)
    (normal_le h) (.of_integral_ne_zero (normal_mass h).ne') (normal_sqrt h)

lemma normal_entropy (h : B.PosDef) :
    entropy (normal B) = entropy (normal (1 : Matrix ι ι ℝ)) - log₂ B.det / 2 := by
  have hp := h.det_pos
  have hm := normal_mass (show (1 : Matrix ι ι ℝ).PosDef from PosDef.one)
  have h1 := change_normal h id continuous_id
  simp only [id_eq] at h1
  have ct : Continuous term := continuous_mul_log.neg.div_const _
  unfold entropy
  rw [change_normal h term ct, h1, mul_div_mul_left _ _ (by positivity : (√B.det)⁻¹ ≠ 0)]
  unfold log₂
  rw [log_mul (by positivity) hm.ne', log_inv, log_sqrt hp.le]
  ring

end C3c.LayerR.Assembly
