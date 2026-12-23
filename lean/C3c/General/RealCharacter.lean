module

public import C3c.General.Mean
public import C3c.General.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! G4 and G5 for real random variables. The proof is the one in
`C3c.General.Character`, with the characters `x ↦ exp(itx)` of `ℝ` in place
of those of `ℤ`. The information inequalities it uses hold in every abelian group. -/

@[expose] public section
noncomputable section
namespace C3c.General
open Finset Cond292.Law
open scoped Classical ComplexConjugate

def χ_real (t x : ℝ) : ℂ := Complex.exp (((t*x : ℝ) : ℂ)*Complex.I)

lemma chi_norm_real (t x : ℝ) : ‖χ_real t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma chi_neg_real (t x : ℝ) : χ_real (-t) x = conj (χ_real t x) := by
  simp [χ_real,← Complex.exp_conj]

lemma chi_rel_real {s t r u v w : ℝ} (h : r*w = s*u + t*v) :
    χ_real r w = χ_real s u * χ_real t v := by
  simp only [χ_real,h,Complex.ofReal_add,add_mul,Complex.exp_add]

variable {Ω : Type} [Fintype Ω] (μ : Cond292.Law Ω)

def cf_real (U : Ω → ℝ) (t : ℝ) := ‖mean μ (χ_real t ∘ U)‖

lemma cf_le_real (U : Ω → ℝ) (t : ℝ) : cf_real μ U t ≤ 1 :=
  mean_bound μ _ (fun _ => chi_norm_real _ _)

lemma cf_pos_real (U : Ω → ℝ) (t : ℝ) : 0 ≤ cf_real μ U t := norm_nonneg _

lemma cf_neg_real (U : Ω → ℝ) (t : ℝ) : cf_real μ U (-t) = cf_real μ U t := by
  simp only [cf_real,Function.comp_def,chi_neg_real,mean_conj,Complex.norm_conj]

lemma cf_cont_real (U : Ω → ℝ) : Continuous (cf_real μ U) := by
  unfold cf_real mean
  simp only [Function.comp_def,χ_real]
  fun_prop

lemma cf_zero_real (U : Ω → ℝ) : cf_real μ U 0 = 1 := by
  simp [cf_real,Function.comp_def,χ_real,mean_const]

lemma cf_transport_real {Ω' : Type} [Fintype Ω'] (ν : Cond292.Law Ω') (p : Ω' → Ω)
    (hp : ∀ f : Ω → ℝ, ν.E (fun i => f (p i)) = μ.E f) (U : Ω → ℝ) (t : ℝ) :
    cf_real ν (U ∘ p) t = cf_real μ U t :=
  congrArg norm (mean_transport μ ν p hp (χ_real t ∘ U))

lemma cf_est_real (U V W : Ω → ℝ) (s t r e : ℝ)
    (rel : ∀ i, r*W i = s*U i + t*V i)
    (h : ‖mean μ (fun i => χ_real s (U i)*χ_real t (V i)) -
      mean μ (χ_real s ∘ U)*mean μ (χ_real t ∘ V)‖ ≤ e) :
    |cf_real μ W r - cf_real μ U s * cf_real μ V t| ≤ e := by
  have eq : (fun i => χ_real s (U i)*χ_real t (V i)) = χ_real r ∘ W :=
    funext fun i => (chi_rel_real (rel i)).symm
  rw [eq] at h
  unfold cf_real
  rw [← norm_mul]
  exact (abs_norm_sub_norm_le _ _).trans h

lemma cf_double_real (U : Ω → ℝ) (t : ℝ) :
    1 - cf_real μ U (2*t)^2 ≤ 4*(1 - cf_real μ U t ^ 2) := by
  let u := χ_real t ∘ U
  have hv := variance μ u (fun _ => chi_norm_real _ _)
  have hs := mean_cs μ (centered μ u) (centered μ u)
  rw [hv,covariance] at hs
  have hn := cf_le_real μ U t
  have hp := cf_pos_real μ U t
  have h := cf_est_real μ U U U t t (2*t) (1-cf_real μ U t^2) (fun i => by ring)
    (le_of_sq_le_sq (by rw [sq (1-cf_real μ U t^2)]; exact hs) (by nlinarith))
  nlinarith [(abs_le.mp h).1,sq_nonneg (1-cf_real μ U (2*t))]

/-- G4 and G5 for real random variables, evaluated at one frequency. -/
lemma frequency_real (S T : Ω → ℝ) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/250)
    (hd : deficit (μ.profile S T) ≤ e^2/2 * Real.log 2)
    (t : ℝ) (ha : 3/4 ≤ cf_real μ S (2*t)) (hb : 3/4 ≤ cf_real μ S t) :
    1-cf_real μ (S-T) t^2 ≤ 16*e ∧ 1-cf_real μ S (2*t)^2 ≤ 28*e := by
  let X := S-T
  let _ : Fintype (Copies X) := @Subtype.fintype (Ω × Ω) (fun z => X z.1 = X z.2)
    (fun _ => Classical.propDecidable _) inferInstance
  let P := S+T
  let D := S-2 • T
  let ν := μ.copies X
  let l : Copies X → Ω := fun z => z.val.1
  let r : Copies X → Ω := fun z => z.val.2
  let Z := fun z => P (l z) - T (r z)
  have hx (z) : S (l z) - T (l z) = S (r z) - T (r z) := z.property
  have hi : info ν (S ∘ l) (S ∘ r) + info ν (P ∘ l) (T ∘ r) + info ν Z (T ∘ l) ≤
      e^2/2 * Real.log 2 := (deficit_info μ S T).trans hd
  have i₁ := info_nonneg ν (S ∘ l) (S ∘ r)
  have i₂ := info_nonneg ν (P ∘ l) (T ∘ r)
  have i₃ := info_nonneg ν Z (T ∘ l)
  have L := cf_transport_real μ ν l (μ.copy_left X)
  have R := cf_transport_real μ ν r (μ.copy_right X)
  have pair (U V W : Copies X → ℝ) (s q : ℝ)
      (h : info ν U V ≤ e^2/2 * Real.log 2) (rel : ∀ z, t*W z = s*U z + q*V z) :=
    cf_est_real ν U V W s q t e rel
      (decorrelate ν U V (χ_real s) (χ_real q) (chi_norm_real _) (chi_norm_real _) he h)
  have cross (U : Ω → ℝ) (s q : ℝ) (rel : ∀ i, t*U i = s*S i + q*X i) :=
    cf_est_real μ S X U s q t _ rel
      (conditional_cs μ X S (χ_real s) (χ_real q) (chi_norm_real _) (chi_norm_real _) he
        (by change info ν (S ∘ l) (S ∘ r) ≤ _; linarith only [hi,i₂,i₃]))
  have z₁ := pair (S ∘ l) (S ∘ r) Z (2*t) (-t) (by linarith only [hi,i₂,i₃]) (by
    intro z
    have eq : Z z = S (l z) + S (l z) - S (r z) := by
      change S (l z) + T (l z) - T (r z) = _
      linarith only [hx z]
    rw [eq]; simp only [Function.comp_apply]; ring)
  have z₂ := pair (P ∘ l) (T ∘ r) Z t (-t) (by linarith only [hi,i₁,i₃]) (by
    intro z; simp only [Z,Function.comp_apply]; ring)
  have z₃ := pair Z (T ∘ l) (D ∘ r) t (-(2*t)) (by linarith only [hi,i₁,i₂]) (by
    intro z
    have eq : (D ∘ r) z = Z z - (T (l z) + T (l z)) := by
      simp only [D,Z,P,Function.comp_apply,Pi.sub_apply,two_nsmul,Pi.add_apply]
      linarith only [hx z]
    rw [eq]; simp only [Function.comp_apply]; ring)
  rw [L,R,cf_neg_real] at z₁ z₂
  rw [R,L,cf_neg_real] at z₃
  have p₁ := cross P (2*t) (-t) (by
    intro i; simp only [P,X,Pi.sub_apply,Pi.add_apply]; ring)
  have p₂ (q : ℝ) : |cf_real μ T q - cf_real μ S q * cf_real μ X q| ≤
      Real.sqrt (e*(1-cf_real μ X q^2)) := by
    have h := cf_est_real μ S X T q (-q) q _ (by
      intro i; simp only [X,Pi.sub_apply]; ring)
      (conditional_cs μ X S (χ_real q) (χ_real (-q)) (chi_norm_real _) (chi_norm_real _) he
        (by change info ν (S ∘ l) (S ∘ r) ≤ _; linarith only [hi,i₂,i₃]))
    change |cf_real μ T q - cf_real μ S q * cf_real μ X (-q)| ≤
      Real.sqrt (e*(1-cf_real μ X (-q)^2)) at h
    rwa [cf_neg_real] at h
  have d := cross D (-t) (2*t) (by
    intro i; simp only [D,X,Pi.sub_apply,two_nsmul,Pi.add_apply]; ring)
  change |cf_real μ P t - cf_real μ S (2*t) * cf_real μ X (-t)| ≤
    Real.sqrt (e*(1-cf_real μ X (-t)^2)) at p₁
  rw [cf_neg_real] at p₁ d
  have upper {u v e : ℝ} (h : |u - v| ≤ e) : u ≤ v + e := by linarith [(abs_le.mp h).2]
  have lower {u v e : ℝ} (h : |u - v| ≤ e) : v - e ≤ u := by linarith [(abs_le.mp h).1]
  have hw := first_bound ha hb (cf_le_real μ X t) (cf_pos_real μ X t) he he' (by
    refine (lower z₁).trans ((upper z₂).trans (add_le_add_left ?_ e))
    exact mul_le_mul (upper p₁) (upper (p₂ t)) (cf_pos_real μ T t)
      ((cf_pos_real μ P t).trans (upper p₁)))
  refine ⟨hw,second_bound (cf_le_real μ S _) (cf_pos_real μ S _) hb (cf_le_real μ S _)
    (cf_pos_real μ X (2*t)) (cf_le_real μ X _) he he'
    (by linarith only [hw,cf_double_real μ X t]) ?_⟩
  refine (lower d).trans ((upper z₃).trans ?_)
  have h := mul_le_mul_of_nonneg_right (upper z₁) (cf_pos_real μ T (2*t))
  have h' := mul_le_mul_of_nonneg_left (upper (p₂ (2*t)))
    (mul_nonneg (cf_pos_real μ S (2*t)) (cf_pos_real μ S t))
  linarith only [h,h',mul_le_mul_of_nonneg_left (cf_le_real μ T (2*t)) he]

end C3c.General
