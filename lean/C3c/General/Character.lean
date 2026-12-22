module

public import C3c.General.Mean
public import C3c.General.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section
namespace C3c.General
open Finset Cond292.Law
open scoped Classical ComplexConjugate

def χ (t : ℝ) (k : ℤ) : ℂ := Complex.exp (((t*k : ℝ) : ℂ)*Complex.I)

lemma chi_norm (t : ℝ) (k : ℤ) : ‖χ t k‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma chi_neg (t : ℝ) (k : ℤ) : χ (-t) k = conj (χ t k) := by
  simp [χ,← Complex.exp_conj]

lemma chi_rel {s t r : ℝ} {u v w : ℤ} (h : r*w = s*u + t*v) :
    χ r w = χ s u * χ t v := by
  simp only [χ,h,Complex.ofReal_add,add_mul,Complex.exp_add]

variable {Ω : Type} [Fintype Ω] (μ : Cond292.Law Ω)

def cf (U : Ω → ℤ) (t : ℝ) := ‖mean μ (χ t ∘ U)‖

lemma cf_le (U : Ω → ℤ) (t : ℝ) : cf μ U t ≤ 1 :=
  mean_bound μ _ (fun _ => chi_norm _ _)

lemma cf_pos (U : Ω → ℤ) (t : ℝ) : 0 ≤ cf μ U t := norm_nonneg _

lemma cf_neg (U : Ω → ℤ) (t : ℝ) : cf μ U (-t) = cf μ U t := by
  simp only [cf,Function.comp_def,chi_neg,mean_conj,Complex.norm_conj]

lemma cf_cont (U : Ω → ℤ) : Continuous (cf μ U) := by
  unfold cf mean
  simp only [Function.comp_def,χ]
  fun_prop

lemma cf_zero (U : Ω → ℤ) : cf μ U 0 = 1 := by
  simp [cf,Function.comp_def,χ,mean_const]

lemma cf_transport {Ω' : Type} [Fintype Ω'] (ν : Cond292.Law Ω') (p : Ω' → Ω)
    (hp : ∀ f : Ω → ℝ, ν.E (fun i => f (p i)) = μ.E f) (U : Ω → ℤ) (t : ℝ) :
    cf ν (U ∘ p) t = cf μ U t :=
  congrArg norm (mean_transport μ ν p hp (χ t ∘ U))

lemma cf_est (U V W : Ω → ℤ) (s t r e : ℝ)
    (rel : ∀ i, r*W i = s*U i + t*V i)
    (h : ‖mean μ (fun i => χ s (U i)*χ t (V i)) - mean μ (χ s ∘ U)*mean μ (χ t ∘ V)‖ ≤ e) :
    |cf μ W r - cf μ U s * cf μ V t| ≤ e := by
  have eq : (fun i => χ s (U i)*χ t (V i)) = χ r ∘ W :=
    funext fun i => (chi_rel (rel i)).symm
  rw [eq] at h
  unfold cf
  rw [← norm_mul]
  exact (abs_norm_sub_norm_le _ _).trans h

lemma cf_double (U : Ω → ℤ) (t : ℝ) :
    1 - cf μ U (2*t)^2 ≤ 4*(1 - cf μ U t ^ 2) := by
  let u := χ t ∘ U
  have hv := variance μ u (fun _ => chi_norm _ _)
  have hs := mean_cs μ (centered μ u) (centered μ u)
  rw [hv,covariance] at hs
  have hn := cf_le μ U t
  have hp := cf_pos μ U t
  have h := cf_est μ U U U t t (2*t) (1-cf μ U t^2) (fun i => by ring)
    (le_of_sq_le_sq (by rw [sq (1-cf μ U t^2)]; exact hs) (by nlinarith))
  nlinarith [(abs_le.mp h).1,sq_nonneg (1-cf μ U (2*t))]


set_option maxHeartbeats 800000 in
/-- G4 and G5, evaluated at one frequency. Each comparison uses exactly
one of the three mutual informations from G1 or the conditional estimate. -/
lemma frequency (S T : Ω → ℤ) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/250)
    (hd : deficit (μ.profile S T) ≤ e^2/2 * Real.log 2)
    (t : ℝ) (ha : 3/4 ≤ cf μ S (2*t)) (hb : 3/4 ≤ cf μ S t) :
    1-cf μ (S-T) t^2 ≤ 16*e ∧ 1-cf μ S (2*t)^2 ≤ 28*e := by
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
  have L := cf_transport μ ν l (μ.copy_left X)
  have R := cf_transport μ ν r (μ.copy_right X)
  have pair (U V W : Copies X → ℤ) (s q : ℝ)
      (h : info ν U V ≤ e^2/2 * Real.log 2) (rel : ∀ z, t*W z = s*U z + q*V z) :=
    cf_est ν U V W s q t e rel
      (decorrelate ν U V (χ s) (χ q) (chi_norm _) (chi_norm _) he h)
  have cross (U : Ω → ℤ) (s q : ℝ) (rel : ∀ i, t*U i = s*S i + q*X i) :=
    cf_est μ S X U s q t _ rel
      (conditional_cs μ X S (χ s) (χ q) (chi_norm _) (chi_norm _) he
        (by change info ν (S ∘ l) (S ∘ r) ≤ _; linarith only [hi,i₂,i₃]))
  have z₁ := pair (S ∘ l) (S ∘ r) Z (2*t) (-t) (by linarith only [hi,i₂,i₃]) (by
    intro z
    have eq : Z z = S (l z) + S (l z) - S (r z) := by
      change S (l z) + T (l z) - T (r z) = _
      have := hx z
      omega
    rw [eq]; simp only [Function.comp_apply]; push_cast; ring)
  have z₂ := pair (P ∘ l) (T ∘ r) Z t (-t) (by linarith only [hi,i₁,i₃]) (by
    intro z; simp only [Z,Function.comp_apply]; push_cast; ring)
  have z₃ := pair Z (T ∘ l) (D ∘ r) t (-(2*t)) (by linarith only [hi,i₁,i₂]) (by
    intro z
    have eq : (D ∘ r) z = Z z - (T (l z) + T (l z)) := by
      simp only [D,Z,P,Function.comp_apply,Pi.sub_apply,two_nsmul,Pi.add_apply]
      have := hx z
      omega
    rw [eq]; simp only [Function.comp_apply]; push_cast; ring)
  rw [L,R,cf_neg] at z₁ z₂
  rw [R,L,cf_neg] at z₃
  have p₁ := cross P (2*t) (-t) (by
    intro i; simp only [P,X,Pi.sub_apply,Pi.add_apply]; push_cast; ring)
  have p₂ (q : ℝ) : |cf μ T q - cf μ S q * cf μ X q| ≤
      Real.sqrt (e*(1-cf μ X q^2)) := by
    have h := cf_est μ S X T q (-q) q _ (by
      intro i; simp only [X,Pi.sub_apply]; push_cast; ring)
      (conditional_cs μ X S (χ q) (χ (-q)) (chi_norm _) (chi_norm _) he
        (by change info ν (S ∘ l) (S ∘ r) ≤ _; linarith only [hi,i₂,i₃]))
    change |cf μ T q - cf μ S q * cf μ X (-q)| ≤ Real.sqrt (e*(1-cf μ X (-q)^2)) at h
    rwa [cf_neg] at h
  have d := cross D (-t) (2*t) (by
    intro i; simp only [D,X,Pi.sub_apply,two_nsmul,Pi.add_apply]; push_cast; ring)
  change |cf μ P t - cf μ S (2*t) * cf μ X (-t)| ≤ Real.sqrt (e*(1-cf μ X (-t)^2)) at p₁
  rw [cf_neg] at p₁ d
  have upper {u v e : ℝ} (h : |u - v| ≤ e) : u ≤ v + e := by linarith [(abs_le.mp h).2]
  have lower {u v e : ℝ} (h : |u - v| ≤ e) : v - e ≤ u := by linarith [(abs_le.mp h).1]
  have hw := first_bound ha hb (cf_le μ X t) (cf_pos μ X t) he he' (by
    refine (lower z₁).trans ((upper z₂).trans (add_le_add_left ?_ e))
    exact mul_le_mul (upper p₁) (upper (p₂ t)) (cf_pos μ T t) ((cf_pos μ P t).trans (upper p₁)))
  refine ⟨hw,second_bound (cf_le μ S _) (cf_pos μ S _) hb (cf_le μ S _)
    (cf_pos μ X (2*t)) (cf_le μ X _) he he' (by linarith only [hw,cf_double μ X t]) ?_⟩
  refine (lower d).trans ((upper z₃).trans ?_)
  have h := mul_le_mul_of_nonneg_right (upper z₁) (cf_pos μ T (2*t))
  have h' := mul_le_mul_of_nonneg_left (upper (p₂ (2*t)))
    (mul_nonneg (cf_pos μ S (2*t)) (cf_pos μ S t))
  linarith only [h,h',mul_le_mul_of_nonneg_left (cf_le μ T (2*t)) he]

end C3c.General
