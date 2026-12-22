module

public import C3c.General.KT
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace C3c.General
open Finset Real
open scoped Classical

/-- Fourth roots turn the scalar divergence bound into a polynomial
inequality. The loss 8/3 is absorbed by log 2 when measuring in bits. -/
lemma scalar_kl {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x-y)^2 ≤ ((10*x+14*y)/9) * (x*(log x-log y)-x+y) := by
  let a := √(√x)
  let b := √(√y)
  have ha : 0 ≤ a := sqrt_nonneg _
  have hb : 0 < b := by unfold b; positivity
  have ea : a^4 = x := by unfold a; rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hx]
  have eb : b^4 = y := by unfold b; rw [show 4 = 2*2 by rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hy.le]
  rw [← ea, ← eb]
  have h : 4*a^3*(a-b) ≤ a^4*(log (a^4)-log (b^4)) := by
    rcases ha.eq_or_lt with e | e
    · rw [← e]; norm_num
    have H := log_le_sub_one_of_pos (div_pos hb e)
    rw [log_div hb.ne' e.ne', le_sub_iff_add_le, le_div_iff₀ e] at H
    rw [log_pow,log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left H (pow_nonneg ha 3)]
  calc
    _ ≤ ((10*a^4+14*b^4)/9) * (4*a^3*(a-b)-a^4+b^4) := by
      have t : 0 ≤ (a-b)^4*(21*a^4+44*a^3*b+50*a^2*b^2+20*a*b^3+5*b^4) := by positivity
      linarith only [t]
    _ ≤ _ := by gcongr

variable {Ω A B : Type} [Fintype Ω] (μ : Cond292.Law Ω)

/-- Finite complex expectation. -/
def mean (u : Ω → ℂ) : ℂ := ∑ i, (μ.w i : ℂ) * u i

lemma sum_mass {R : Type} [CommRing R] [Algebra ℝ R] (f : Ω → A)
    (s : Finset A) (hs : ∀ i, f i ∈ s) (u : A → R) :
    ∑ a ∈ s, algebraMap ℝ R (μ.mass f a) * u a =
      ∑ i, algebraMap ℝ R (μ.w i) * u (f i) := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := s) (fun i _ => hs i)
    (fun i => algebraMap ℝ R (μ.w i) * u (f i))]
  refine sum_congr rfl fun a _ => ?_
  rw [Cond292.Law.mass, map_sum, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma sum_mass_real (f : Ω → A) (s : Finset A) (hs : ∀ i, f i ∈ s) (u : A → ℝ) :
    ∑ a ∈ s, μ.mass f a * u a = μ.E (fun i => u (f i)) :=
  sum_mass μ f s hs u

lemma total_mass (f : Ω → A) (s : Finset A) (hs : ∀ i, f i ∈ s) :
    ∑ a ∈ s, μ.mass f a = 1 := by
  simpa only [mul_one, μ.E_const] using sum_mass_real μ f s hs (fun _ => 1)

lemma mass_nonneg (f : Ω → A) (a : A) : 0 ≤ μ.mass f a :=
  sum_nonneg fun i _ => (μ.pos i).le

lemma pinsker_sum {ι : Type} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 < q i)
    (ep : ∑ i ∈ s, p i = 1) (eq : ∑ i ∈ s, q i = 1) :
    (∑ i ∈ s, |p i-q i|)^2 ≤ 8/3 * ∑ i ∈ s, p i * (log (p i)-log (q i)) := by
  let a i := (10*p i+14*q i)/9
  let b i := p i*(log (p i)-log (q i))-p i+q i
  have ha (i) (hi : i ∈ s) : 0 < a i := by
    have := hp i hi
    have := hq i hi
    unfold a
    positivity
  have h i (hi : i ∈ s) : |p i-q i|^2 ≤ a i*b i := by rw [sq_abs]; exact scalar_kl (hp i hi) (hq i hi)
  have hb i (hi : i ∈ s) := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h i hi)) (ha i hi)
  have t := sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i hi => (ha i hi).le) hb h
  simp only [a,b,div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,ep,eq,sub_add_cancel] at t
  convert t using 2
  norm_num

/-- G2 for an arbitrary bounded complex function on the product. -/
theorem pinsker (f : Ω → A) (g : Ω → B) (u : A → B → ℂ)
    (hu : ∀ a b, ‖u a b‖ ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (hi : info μ f g ≤ e^2/2 * log 2) :
    ‖mean μ (fun i => u (f i) (g i)) -
      mean μ (fun i => mean μ (fun j => u (f i) (g j)))‖ ≤ e := by
  let s := univ.image f
  let t := univ.image g
  let F := fun i => (f i,g i)
  let p := μ.mass F
  let q := fun z : A × B => μ.mass f z.1 * μ.mass g z.2
  have hs (i) : f i ∈ s := mem_image_of_mem _ (mem_univ _)
  have ht (i) : g i ∈ t := mem_image_of_mem _ (mem_univ _)
  have hst i : F i ∈ s ×ˢ t := mem_product.mpr ⟨hs i, ht i⟩
  have hq z (hz : z ∈ s ×ˢ t) : 0 < q z := by
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
    obtain ⟨i,_,ei⟩ := mem_image.mp hz₁
    obtain ⟨j,_,ej⟩ := mem_image.mp hz₂
    unfold q
    rw [← ei,← ej]
    exact mul_pos (μ.mass_pos f i) (μ.mass_pos g j)
  have eq : ∑ z ∈ s ×ˢ t, q z = 1 := by
    rw [sum_product]
    simp only [q, ← mul_sum, total_mass μ g t ht, mul_one, total_mass μ f s hs]
  have hkl := pinsker_sum (s ×ˢ t) p q (fun i _ => mass_nonneg μ F i) hq
    (total_mass μ F _ hst) eq
  have hk : ∑ z ∈ s ×ˢ t, p z * (log (p z)-log (q z)) = info μ f g := by
    rw [sum_mass_real μ F _ hst (fun z => log (p z)-log (q z))]
    unfold info Cond292.Law.H
    rw [← μ.E_add, ← μ.E_sub]
    congr 1
    funext i
    change log (μ.mass F (F i)) - log (μ.mass f (f i) * μ.mass g (g i)) =
      -log (μ.mass f (f i)) + -log (μ.mass g (g i)) - -log (μ.mass F (F i))
    rw [log_mul (μ.mass_pos f i).ne' (μ.mass_pos g i).ne']
    ring
  rw [hk] at hkl
  have hj : ∑ z ∈ s ×ˢ t, (p z : ℂ)*u z.1 z.2 = mean μ (fun i => u (f i) (g i)) :=
    sum_mass μ F _ hst (fun z => u z.1 z.2)
  have hprod : ∑ z ∈ s ×ˢ t, (q z : ℂ)*u z.1 z.2 =
      mean μ (fun i => mean μ (fun j => u (f i) (g j))) := by
    rw [sum_product]
    simp only [q,Complex.ofReal_mul,mul_assoc,← mul_sum]
    have aux (a : A) : ∑ b ∈ t, (μ.mass g b : ℂ)*u a b = mean μ (fun j => u a (g j)) :=
      sum_mass μ g t ht (u a)
    simp_rw [aux]
    exact sum_mass μ f s hs (fun a => mean μ fun j => u a (g j))
  rw [← hj, ← hprod, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun z => |p z-q z|) ?_).trans ?_)
  · intro z _
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu _ _)
  · apply le_of_sq_le_sq _ he
    linarith only [hkl,hi,mul_le_mul_of_nonneg_left (show log 2 ≤ 3/4 by
      linarith [log_two_lt_d9]) (sq_nonneg e)]

end C3c.General
