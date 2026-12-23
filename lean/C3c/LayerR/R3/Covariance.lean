module

public import C3c.LayerR.R3.Gram

/-! K9. Arbitrary nonsingular Gaussian pairs in the coordinates of D2.
As in D7 the common differential entropy translation has been removed. -/

@[expose] public section

noncomputable section
namespace C3c.LayerR.R3
open C3c.Classes Matrix
open scoped InnerProductSpace MatrixOrder ComplexOrder

abbrev Covariance (m : ℕ) := Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ

variable {m : ℕ}

/-- Covariance of the vector x S + y T, in the order (S,T). -/
def formCov (C : Covariance m) (x y : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    x*x*C (.inl i) (.inl j) + x*y*C (.inl i) (.inr j) +
    y*x*C (.inr i) (.inl j) + y*y*C (.inr i) (.inr j)

def vectorGaussian (C : Covariance m) : Profile :=
  let H := fun x y => log₂ (formCov C x y).det / 2
  ⟨H 1 0, H 0 1, H 1 1, H 1 (-1), H 1 (-2), log₂ C.det / 2⟩

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma real_gram {M : Matrix ι ι ℝ} (hm : M.PosDef) :
    ∃ X : ι → EuclideanSpace ℂ ι, LinearIndependent ℂ X ∧ gram ℂ X = M.map Complex.ofReal := by
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.posSemidef.nonneg
  let X : ι → EuclideanSpace ℂ ι := fun i => WithLp.toLp 2 fun j => (B j i : ℂ)
  have hg : gram ℂ X = M.map Complex.ofReal := by
    rw [hb, star_eq_conjTranspose]
    ext i j
    rw [gram_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [X, dotProduct, Matrix.mul_apply, mul_comm]
  refine ⟨X, det_gram_ne_zero_iff_linearIndependent.mp ?_, hg⟩
  rw [hg]
  change (Complex.ofRealHom.mapMatrix M).det ≠ 0
  rw [← RingHom.map_det]
  exact Complex.ofReal_ne_zero.mpr hm.det_pos.ne'

lemma real_bits {M : Matrix ι ι ℝ} {X : ι → E} (h : gram ℂ X = M.map Complex.ofReal) :
    log₂ (vol X) = log₂ M.det := by
  rw [vol,h]
  change log₂ ‖(Complex.ofRealHom.mapMatrix M).det‖ = _
  rw [← RingHom.map_det]
  change log₂ ‖(M.det : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, log₂, Real.log_abs]
  rfl

lemma gram_form {S T : Fin m → E} {C : Covariance m}
    (h : gram ℂ (Sum.elim S T) = C.map Complex.ofReal) (x y : ℝ) :
    gram ℂ (form S T x y) = (formCov C x y).map Complex.ofReal := by
  have he (i j) := congrArg (fun M => M i j) h
  simp only [gram_apply, Matrix.map_apply] at he
  ext i j
  rw [gram_apply, form, form, inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have h₁ : ⟪S i, S j⟫_ℂ = _ := he (.inl i) (.inl j)
  have h₂ : ⟪S i, T j⟫_ℂ = _ := he (.inl i) (.inr j)
  have h₃ : ⟪T i, S j⟫_ℂ = _ := he (.inr i) (.inl j)
  have h₄ : ⟪T i, T j⟫_ℂ = _ := he (.inr i) (.inr j)
  rw [h₁,h₂,h₃,h₄]
  simp only [formCov, Matrix.map_apply, of_apply, Complex.ofReal_add, Complex.ofReal_mul]
  ring

lemma covariance_profile {C : Covariance m} (hC : C.PosDef) :
    ∃ S T : Fin m → EuclideanSpace ℂ (Fin m ⊕ Fin m),
      LinearIndependent ℂ (Sum.elim S T) ∧ vectorGaussian C = gProfile S T := by
  obtain ⟨X,hX,hg⟩ := real_gram hC
  let S := X ∘ Sum.inl
  let T := X ∘ Sum.inr
  have he : Sum.elim S T = X := by
    funext i
    cases i <;> rfl
  have hj : gram ℂ (Sum.elim S T) = C.map Complex.ofReal := by rw [he, hg]
  have hf (x y : ℝ) := real_bits (gram_form hj x y)
  refine ⟨S,T,by rw [he]; exact hX,?_⟩
  simp only [vectorGaussian, gProfile, hf, real_bits hj]

end C3c.LayerR.R3
