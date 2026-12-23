module

public import C3c.Classes.Transfer
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.Order

/-! Gram determinants implement the Gaussian chain rule after complexification.
We work with squared volumes. Each entropy in bits is half their logarithm. -/

@[expose] public section

noncomputable section
namespace C3c.LayerR.R3
open C3c.Classes Matrix Submodule
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


def vol (X : ι → E) := ‖(gram ℂ X).det‖

def mix (X : ι → E) (U : Matrix ι κ ℂ) (j : κ) := ∑ i, U i j • X i

def form (S T : ι → E) (x y : ℝ) (i : ι) := (x : ℂ) • S i + (y : ℂ) • T i

def gProfile (S T : ι → E) : Profile :=
  let H := fun x y => log₂ (vol (form S T x y)) / 2
  ⟨H 1 0, H 0 1, H 1 1, H 1 (-1), H 1 (-2), log₂ (vol (Sum.elim S T)) / 2⟩

lemma vol_pos {X : ι → E} : 0 < vol X ↔ LinearIndependent ℂ X := by
  rw [vol, norm_pos_iff, det_gram_ne_zero_iff_linearIndependent]

lemma vol_reindex (X : ι → E) (e : κ ≃ ι) : vol (X ∘ e) = vol X := by
  rw [vol, ← submatrix_gram, det_submatrix_equiv_self, vol]

lemma vol_mix (X : ι → E) (U : Matrix ι ι ℂ) :
    vol (mix X U) = vol X * ‖U.det‖^2 := by
  have h : gram ℂ (mix X U) = Uᴴ * (gram ℂ X * U) := by
    ext i j
    rw [gram_apply, mix, mix, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, Matrix.mul_apply,
      conjTranspose_apply, Complex.star_def, Finset.mul_sum, gram_apply]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [vol, h, det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star, vol]
  ring

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma form_mix (S T : ι → E) (U : Matrix ι κ ℂ) (x y : ℝ) :
    form (mix S U) (mix T U) x y = mix (form S T x y) U := by
  funext j
  simp only [form, mix, Finset.smul_sum, smul_add, Finset.sum_add_distrib, smul_comm (U _ j)]

lemma joint_mix (S T : ι → E) (U : Matrix ι ι ℂ) :
    vol (Sum.elim (mix S U) (mix T U)) = vol (Sum.elim S T) * (‖U.det‖^2)^2 := by
  have h : Sum.elim (mix S U) (mix T U) =
      mix (Sum.elim S T) (fromBlocks U 0 0 U) := by
    funext i
    cases i <;> simp [mix, Fintype.sum_sum_type]
  rw [h, vol_mix, det_fromBlocks_zero₂₁, norm_mul, sq ‖U.det‖]

omit [DecidableEq ι] in
lemma form_indep {S T : ι → E} (h : LinearIndependent ℂ (Sum.elim S T))
    {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) : LinearIndependent ℂ (form S T x y) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  let f : ι ⊕ ι → ℂ := Sum.elim (fun i => g i * x) (fun i => g i * y)
  have he : ∑ j, f j • Sum.elim S T j = 0 := by
    simpa only [Fintype.sum_sum_type, f, Sum.elim_inl, Sum.elim_inr, form, smul_add,
      Finset.sum_add_distrib, smul_smul] using hg
  have hz := Fintype.linearIndependent_iff.mp h f he
  rcases hxy with hx | hy
  · simpa [f, hx] using hz (.inl i)
  · simpa [f, hy] using hz (.inr i)

lemma half_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log₂ (x*y)/2 = log₂ x/2 + log₂ y/2 := by
  unfold log₂
  rw [Real.log_mul hx.ne' hy.ne']
  ring

lemma L_mix {w : Weights} (hw : w.admissible) {S T : ι → E}
    (h : LinearIndependent ℂ (Sum.elim S T)) {U : Matrix ι ι ℂ} (hu : U.det ≠ 0) :
    w.L (gProfile (mix S U) (mix T U)) = w.L (gProfile S T) := by
  have hp : 0 < ‖U.det‖^2 := by positivity
  have hf (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :=
    half_mul (vol_pos.mpr (form_indep h hxy)) hp
  simp only [Weights.L, gProfile, form_mix, vol_mix, joint_mix]
  rw [hf 1 0 (by norm_num), hf 0 1 (by norm_num), hf 1 1 (by norm_num),
    hf 1 (-1) (by norm_num), hf 1 (-2) (by norm_num),
    half_mul (vol_pos.mpr h) (pow_pos hp 2), pow_two (‖U.det‖^2), half_mul hp hp]
  linarith only [congrArg (· * (log₂ (‖U.det‖^2)/2)) hw.2.2.2.2.2]

end C3c.LayerR.R3
