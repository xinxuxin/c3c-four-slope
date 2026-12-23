module

public import C3c.LayerR.Assembly.Normal
public import C3c.LayerR.Assembly.Construction
public import C3c.LayerR.Assembly.Coordinates

/-! Complete the square on each row fibre, with no independence
assumption between the Gaussian coordinates. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 R3 MeasureTheory Matrix Real
open scoped Classical

variable {m : ℕ}

def pack (z : Space m) := Sum.elim z.1 z.2

def unpack (v : Fin m ⊕ Fin m → ℝ) : Space m := (v ∘ Sum.inl, v ∘ Sum.inr)

def coeff : Row → ℝ × ℝ
  | .s => (1,0)
  | .t => (0,1)
  | .plus => (1,1)
  | .minus => (1,-1)
  | .target => (1,-2)

def proj (a : Row) : Matrix (Fin m) (Fin m ⊕ Fin m) ℝ :=
  fromCols ((coeff a).1 • 1) ((coeff a).2 • 1)

def fibre (a : Row) : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ :=
  match a with
  | .t => fromRows 1 0
  | _ => fromRows ((-(coeff a).2) • 1) 1

lemma proj_apply (a : Row) (z : Space m) : proj a *ᵥ pack z = a.form z := by
  simp only [proj,fromCols_mulVec,smul_mulVec,one_mulVec]
  change (coeff a).1 • z.1 + (coeff a).2 • z.2 = _
  cases a
  · simp [coeff]; rfl
  · simp [coeff]; rfl
  · simp [coeff]; rfl
  · simp [coeff,← sub_eq_add_neg]; rfl
  · change (1:ℝ) • z.1 + (-2:ℝ) • z.2 = z.1 - 2 • z.2
    simp [two_smul, sub_eq_add_neg]

lemma fibre_apply (a : Row) (y : Axis m) : fibre a *ᵥ y = pack (chart a 0 y) := by
  cases a <;> simp [fibre, fromRows_mulVec, neg_mulVec, add_mulVec, coeff, pack, chart, two_smul]

lemma proj_cov (a : Row) (C : Covariance m) :
    proj a * C * (proj a)ᴴ = formCov C (coeff a).1 (coeff a).2 := by
  ext i j
  simp [proj, formCov, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  ring

lemma proj_pd {C : Covariance m} (hC : C.PosDef) (a : Row) :
    (proj a * C * (proj a)ᴴ).PosDef := by
  apply hC.mul_mul_conjTranspose_same
  intro x y h
  change x ᵥ* proj a = y ᵥ* proj a at h
  have hv (z : Axis m) : x ⬝ᵥ z = y ⬝ᵥ z := by
    have he : proj a *ᵥ pack (chart a z 0) = z := (proj_apply ..).trans (chart_form ..)
    calc
      _ = x ⬝ᵥ proj a *ᵥ pack (chart a z 0) := by rw [he]
      _ = _ := by rw [dotProduct_mulVec, h, ← dotProduct_mulVec, he]
  funext i
  simpa using hv (Pi.single i 1)

lemma fibre_pd {C : Covariance m} (hC : C.PosDef) (a : Row) :
    ((fibre a)ᴴ * C⁻¹ * fibre a).PosDef := by
  apply hC.inv.conjTranspose_mul_mul_same
  intro x y he
  rw [fibre_apply, fibre_apply] at he
  have h : chart a 0 x = chart a 0 y := congrArg unpack he
  exact (chart_other a 0 x).symm.trans ((congrArg a.other h).trans (chart_other ..))

lemma chart_split (a : Row) (z : Space m) (y : Axis m) :
    pack (chart a (a.form z) y) = pack z + fibre a *ᵥ (y - a.other z) := by
  rw [fibre_apply]
  have h : chart a (a.form z) y = z + chart a 0 (y-a.other z) := by
    apply a.recover
    · rw [chart_form, map_add, chart_form, add_zero]
    · have he (u v : Space m) : a.other (u+v) = a.other u + a.other v := by
        cases a <;> rfl
      rw [chart_other, he, chart_other, add_sub_cancel]
  rw [h]
  funext i
  cases i <;> rfl

lemma square_completion {C : Covariance m} (hC : C.PosDef) (a : Row) (x : Axis m) :
    ∃ b : Axis m, ∀ y, bell C (chart a x y) =
      normal (proj a * C * (proj a)ᴴ)⁻¹ x *
        normal ((fibre a)ᴴ * C⁻¹ * fibre a) (y-b) := by
  let F := proj (m := m) a
  let U := fibre (m := m) a
  let D := F * C * Fᴴ
  let t := D⁻¹ *ᵥ x
  let z := C *ᵥ Fᴴ *ᵥ t
  have hz : F *ᵥ z = x := by
    have hd : D.PosDef := proj_pd hC a
    unfold z t
    rw [mulVec_mulVec _ F C, mulVec_mulVec _ (F*C) Fᴴ, mulVec_mulVec,
      show F*C*Fᴴ = D from rfl, mul_nonsing_inv _ hd.det_pos.ne'.isUnit, one_mulVec]
  have hz' : C⁻¹ *ᵥ z = Fᵀ *ᵥ t := by
    unfold z
    rw [mulVec_mulVec, nonsing_inv_mul _ hC.det_pos.ne'.isUnit, one_mulVec,
      conjTranspose_eq_transpose_of_trivial]
  have he (v) : v ⬝ᵥ C⁻¹ *ᵥ z = (F *ᵥ v) ⬝ᵥ t := by
    rw [hz', dotProduct_mulVec, vecMul_transpose]
  have hu : pack (unpack z) = z := by funext i; cases i <;> rfl
  have hx : a.form (unpack z) = x := by rw [← proj_apply, hu]; exact hz
  refine ⟨a.other (unpack z), fun y => ?_⟩
  let r := y - a.other (unpack z)
  let w := U *ᵥ r
  have hw : F *ᵥ w = 0 := by
    unfold w U F
    rw [fibre_apply, proj_apply, chart_form]
  have hp : pack (chart a x y) = z+w := by
    conv_lhs => arg 1; arg 2; rw [← hx]
    rw [chart_split, hu]
  have ho : w ⬝ᵥ C⁻¹ *ᵥ z = 0 := by rw [he,hw,zero_dotProduct]
  have ho' : z ⬝ᵥ C⁻¹ *ᵥ w = 0 := by
    simpa [ho] using hC.inv.isHermitian.star_dotProduct_mulVec_comm z w
  have hq : w ⬝ᵥ C⁻¹ *ᵥ w = r ⬝ᵥ (Uᴴ*C⁻¹*U) *ᵥ r := by
    rw [conjTranspose_eq_transpose_of_trivial, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec r Uᵀ, vecMul_transpose]
  change exp (-(pack (chart a x y) ⬝ᵥ C⁻¹ *ᵥ pack (chart a x y))/2) =
    exp (-(x ⬝ᵥ t)/2) * exp (-(r ⬝ᵥ (Uᴴ*C⁻¹*U) *ᵥ r)/2)
  rw [hp, ← exp_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    ho, ho', hq, he, hz]
  congr 1
  ring

end C3c.LayerR.Assembly
