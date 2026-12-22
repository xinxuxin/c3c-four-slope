module

public import C3c.General.Pinsker

@[expose] public section
noncomputable section
namespace C3c.General
open Finset Cond292.Law
open scoped Classical ComplexConjugate

variable {Ω A B : Type} [Fintype Ω] (μ : Cond292.Law Ω)

lemma mean_sub (u v : Ω → ℂ) :
    mean μ (fun i => u i - v i) = mean μ u - mean μ v := by
  simp only [mean, mul_sub, sum_sub_distrib]

lemma mean_mul (u : Ω → ℂ) (c : ℂ) :
    mean μ (fun i => u i * c) = mean μ u * c := by
  simp only [mean, sum_mul, mul_assoc]

lemma mul_mean (c : ℂ) (u : Ω → ℂ) :
    mean μ (fun i => c * u i) = c * mean μ u := by
  simp only [mean, mul_sum, mul_left_comm c]

lemma mean_const (c : ℂ) : mean μ (fun _ => c) = c := by
  rw [mean, ← sum_mul, ← Complex.ofReal_sum, μ.total]
  simp

lemma mean_conj (u : Ω → ℂ) : mean μ (fun i => conj (u i)) = conj (mean μ u) := by
  simp [mean]

lemma mean_bound (u : Ω → ℂ) (hu : ∀ i, ‖u i‖ = 1) : ‖mean μ u‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  convert μ.total using 1
  exact sum_congr rfl fun i _ => by simp [hu,abs_of_pos (μ.pos i)]

lemma decorrelate (f : Ω → A) (g : Ω → B) (u : A → ℂ) (v : B → ℂ)
    (hu : ∀ a, ‖u a‖ = 1) (hv : ∀ b, ‖v b‖ = 1)
    {e : ℝ} (he : 0 ≤ e) (hi : info μ f g ≤ e^2/2 * Real.log 2) :
    ‖mean μ (fun i => u (f i)*v (g i)) - mean μ (u ∘ f)*mean μ (v ∘ g)‖ ≤ e := by
  have h := pinsker μ f g (fun a b => u a * v b) (by simp [hu,hv]) he hi
  simpa only [mul_mean,mean_mul,Function.comp_def] using h

lemma mean_cs (u v : Ω → ℂ) :
    ‖mean μ (fun i => u i*v i)‖^2 ≤ μ.E (fun i => ‖u i‖^2) * μ.E (fun i => ‖v i‖^2) := by
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => mul_nonneg (μ.pos i).le (sq_nonneg _)
  · exact fun i _ => mul_nonneg (μ.pos i).le (sq_nonneg _)
  intro i _
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (μ.pos i)]
  exact le_of_eq (by ring)

def centered (u : Ω → ℂ) i := u i - mean μ u

lemma covariance (u v : Ω → ℂ) :
    mean μ (fun i => centered μ u i * centered μ v i) =
      mean μ (fun i => u i*v i) - mean μ u * mean μ v := by
  simp only [centered,sub_mul,mul_sub,mean_sub,mean_mul,mul_mean,mean_const]
  ring

lemma mean_square (u : Ω → ℂ) :
    mean μ (fun i => u i * conj (u i)) = (μ.E fun i => ‖u i‖^2 : ℝ) := by
  simp only [mean,E,Complex.mul_conj',Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow]

lemma variance (u : Ω → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    μ.E (fun i => ‖centered μ u i‖^2) = 1 - ‖mean μ u‖^2 := by
  have h := covariance μ u (fun i => conj (u i))
  have hc : centered μ (fun i => conj (u i)) = fun i => conj (centered μ u i) := by
    funext i
    simp only [centered,mean_conj,map_sub]
  rw [hc,mean_square,mean_square,mean_conj,Complex.mul_conj'] at h
  simp only [hu,one_pow,μ.E_const] at h
  exact_mod_cast h

lemma mean_transport {Ω' : Type} [Fintype Ω'] (ν : Cond292.Law Ω') (p : Ω' → Ω)
    (hp : ∀ f : Ω → ℝ, ν.E (fun i => f (p i)) = μ.E f) (u : Ω → ℂ) :
    mean ν (u ∘ p) = mean μ u := by
  apply Complex.ext
  · simpa [mean,E,Complex.re_sum] using hp (fun i => (u i).re)
  · simpa [mean,E,Complex.im_sum] using hp (fun i => (u i).im)

variable (X : Ω → A)

def conditional (u : Ω → ℂ) (x : A) :=
  ∑ i ∈ univ.filter (fun i => X i = x), (μ.w i : ℂ) / μ.mass X x * u i

lemma copy_mean (u v : Ω → ℂ) :
    mean (μ.copies X) (fun z => u z.val.1 * v z.val.2) =
      mean μ (fun i => u i * conditional μ X v (X i)) := by
  let F (i j : Ω) := u i * v j
  have h : mean (μ.copies X) (fun z => u z.val.1 * v z.val.2) =
      ∑ i, ∑ j ∈ univ.filter (fun j => X j = X i),
        ((μ.w i * μ.w j / μ.mass X (X i) : ℝ) : ℂ) * F i j := by
    apply Complex.ext
    · simpa [mean,copies,F,Complex.re_sum] using μ.copies_sum X (fun i j => (F i j).re)
    · simpa [mean,copies,F,Complex.im_sum] using μ.copies_sum X (fun i j => (F i j).im)
  rw [h]
  simp only [mean,conditional,mul_sum,Complex.ofReal_div,Complex.ofReal_mul,F]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring


lemma conditional_cross (v : A → ℂ) (u : Ω → ℂ) :
    mean μ (fun i => v (X i) * conditional μ X u (X i)) =
    mean μ (fun i => v (X i) * u i) := by
  erw [← copy_mean μ X (v ∘ X) u]
  refine Eq.trans ?_ (mean_transport μ (μ.copies X) (fun z => z.val.2)
    (μ.copy_right X) (fun i => v (X i) * u i))
  congr 1
  funext z
  simp only [Function.comp_apply,z.property]

/-- The squared norm of a conditional expectation is an expectation
over two independent copies given X. -/
lemma conditional_square (u : Ω → ℂ) :
    (μ.E (fun i => ‖conditional μ X u (X i)‖^2) : ℂ) =
      mean (μ.copies X) (fun z => u z.val.1 * conj (u z.val.2)) := by
  rw [← mean_square μ (fun i => conditional μ X u (X i)),
    copy_mean μ X u (fun i => conj (u i))]
  have hc (x) : conditional μ X (fun i => conj (u i)) x = conj (conditional μ X u x) := by
    simp [conditional]
  simp_rw [hc, mul_comm _ (conj _)]
  exact conditional_cross μ X (fun x => conj (conditional μ X u x)) u

/-- G3. Conditional variance and the resulting cross-term estimate. -/
lemma conditional_variance (f : Ω → B) (u : B → ℂ) (hu : ∀ b, ‖u b‖ = 1)
    {e : ℝ} (he : 0 ≤ e)
    (hi : info (μ.copies X) (fun z => f z.val.1) (fun z => f z.val.2) ≤ e^2/2 * Real.log 2) :
    μ.E (fun i => ‖conditional μ X (centered μ (u ∘ f)) (X i)‖^2) ≤ e := by
  let w := u ∘ f
  let ν := μ.copies X
  let a : Copies X → Ω := fun z => z.val.1
  let b : Copies X → Ω := fun z => z.val.2
  have l : mean ν (w ∘ a) = mean μ w := mean_transport μ ν a (μ.copy_left X) w
  have r : mean ν (fun z => conj (w (b z))) = conj (mean μ w) := by
    rw [← mean_conj]
    exact mean_transport μ ν b (μ.copy_right X) (fun i => conj (w i))
  have h : ‖mean ν (fun z => w (a z)*conj (w (b z))) -
      mean ν (w ∘ a)*mean ν (fun z => conj (w (b z)))‖ ≤ e :=
    decorrelate ν (f ∘ a) (f ∘ b) u (fun y => conj (u y)) hu (by simp [hu]) he hi
  have hc := covariance ν (w ∘ a) (fun z => conj (w (b z)))
  erw [← hc] at h
  have hn : 0 ≤ μ.E (fun i => ‖conditional μ X (centered μ w) (X i)‖^2) :=
    sum_nonneg fun i _ => mul_nonneg (μ.pos i).le (sq_nonneg _)
  rw [← abs_of_nonneg hn, ← Real.norm_eq_abs, ← Complex.norm_real, conditional_square]
  simp only [centered,l,r,Function.comp_apply,map_sub] at h ⊢
  exact h

lemma conditional_cs (f : Ω → B) (u : B → ℂ) (v : A → ℂ)
    (hu : ∀ b, ‖u b‖ = 1) (hv : ∀ a, ‖v a‖ = 1) {e : ℝ} (he : 0 ≤ e)
    (hi : info (μ.copies X) (fun z => f z.val.1) (fun z => f z.val.2) ≤ e^2/2 * Real.log 2) :
    ‖mean μ (fun i => u (f i)*v (X i)) - mean μ (u ∘ f)*mean μ (v ∘ X)‖ ≤
      Real.sqrt (e*(1-‖mean μ (v ∘ X)‖^2)) := by
  let w := centered μ (u ∘ f)
  let k := fun x => v x - mean μ (v ∘ X)
  have hc : mean μ (fun i => centered μ (u ∘ f) i * centered μ (v ∘ X) i) =
      mean μ (fun i => conditional μ X w (X i) * centered μ (v ∘ X) i) := by
    simp_rw [mul_comm _ (centered μ (v ∘ X) _)]
    exact (conditional_cross μ X k w).symm
  erw [← covariance μ (u ∘ f) (v ∘ X),hc]
  apply Real.le_sqrt_of_sq_le
  refine (mean_cs μ _ _).trans ?_
  rw [← variance μ (v ∘ X) (fun i => hv _)]
  exact mul_le_mul_of_nonneg_right (conditional_variance μ X f u hu he hi)
    (sum_nonneg fun i _ => mul_nonneg (μ.pos i).le (sq_nonneg _))

end C3c.General
