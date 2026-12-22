module

public import C3c.General.Character

@[expose] public section
noncomputable section
namespace C3c.General
open Finset Real
open scoped Classical ComplexConjugate

/-- Finite orthogonality. Averaging t and t + π/k kills frequency k,
leaves frequency zero fixed, and creates no new frequencies. -/
lemma constant_term {ι : Type} (s : Finset ι) (k : ι → ℤ) (c : ι → ℂ) (b : ℝ)
    (h : ∀ t, b ≤ (∑ i ∈ s, c i * χ t (k i)).re) :
    b ≤ (∑ i ∈ s, if k i = 0 then c i else 0).re := by
  induction s using Finset.induction_on generalizing c b with
  | empty => simpa using h 0
  | @insert i s hi ih =>
    simp only [sum_insert hi,Complex.add_re] at h ⊢
    by_cases hz : k i = 0
    · rw [ite_eq_left hz,← sub_le_iff_le_add']
      apply ih
      intro t
      have ht := h t
      simpa [hz,χ,sub_le_iff_le_add',add_comm] using ht
    let d := π / k i
    have hd : χ d (k i) = -1 := by
      have hn : (k i:ℝ) ≠ 0 := by exact_mod_cast hz
      rw [χ, show d * k i = π from div_mul_cancel₀ _ hn, Complex.exp_pi_mul_I]
    have shift t j : χ (t+d) (k j) = χ t (k j)*χ d (k j) := chi_rel (by ring)
    let a := fun j => c j * (1 + χ d (k j))/2
    have eq : (∑ j ∈ s, if k j = 0 then a j else 0) =
        ∑ j ∈ s, if k j = 0 then c j else 0 := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : k j = 0
      · simp [hj,a,χ]; ring
      · simp [hj]
    rw [ite_eq_right hz,Complex.zero_re,zero_add,← eq]
    apply ih
    intro t
    have aux : 2 * (∑ j ∈ s, a j * χ t (k j)) =
        (∑ j ∈ s, c j * χ t (k j)) + ∑ j ∈ s, c j * χ (t+d) (k j) := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [shift]; unfold a; ring
    have ha := congrArg Complex.re aux
    have ht := h (t+d)
    rw [shift,hd] at ht
    have h₀ := h t
    simp at ha ht h₀ ⊢
    linarith only [ha, ht, h₀]

variable {Ω : Type} [Fintype Ω] (μ : Cond292.Law Ω)

/-- G7. Extract the diagonal in the squared modulus using finite
orthogonality, and bound the sum of squared masses by the largest mass. -/
lemma large_mass (U : Ω → ℤ) (b : ℝ) (h : ∀ t, b ≤ cf μ U t ^ 2) :
    ∃ a, b ≤ μ.mass U a := by
  let k (z : Ω × Ω) := U z.1 - U z.2
  let c (z : Ω × Ω) : ℂ := μ.w z.1 * (μ.w z.2 : ℂ)
  have eq (t) : (∑ z, c z * χ t (k z)) = ((cf μ U t : ℂ)^2) := by
    unfold cf
    rw [← Complex.mul_conj',mean,map_sum,Fintype.sum_prod_type]
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have e : χ t (k (i,j)) = χ t (U i) * χ (-t) (U j) :=
      chi_rel (by simp only [k]; push_cast; ring)
    rw [e,chi_neg]
    simp only [c,Function.comp_apply,map_mul,Complex.conj_ofReal]
    ring
  have hb := constant_term univ k c b (by intro t; rw [eq,← Complex.ofReal_pow,Complex.ofReal_re]; exact h t)
  have he : (∑ z, if k z = 0 then c z else 0).re = μ.E (fun i => μ.mass U (U i)) := by
    rw [Fintype.sum_prod_type]
    simp only [k,c,sub_eq_zero,Complex.re_sum,apply_ite Complex.re,Complex.zero_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Cond292.Law.E,Cond292.Law.mass,sum_filter,mul_sum,mul_ite,eq_comm]
  rw [he] at hb
  by_contra! hlt
  have hne : (univ : Finset Ω).Nonempty := by
    by_contra hh
    have := μ.total
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at this
    exact zero_ne_one this
  have ht : μ.E (fun i => μ.mass U (U i)) < μ.E (fun _ => b) :=
    sum_lt_sum_of_nonempty hne fun i _ => mul_lt_mul_of_pos_left (hlt _) (μ.pos i)
  rw [μ.E_const] at ht
  exact ht.not_ge hb


/-- The intersection of the large S and S−T atoms determines the pair. -/
lemma heavy (S T : Ω → ℤ) (hd : deficit (μ.profile S T) < Real.log 2 / 125000) :
    ∃ a : ℤ × ℤ, 4/5 ≤ μ.mass (fun i => (S i,T i)) a := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let e := √(2*deficit (μ.profile S T) / log 2)
  have he : 0 ≤ e := sqrt_nonneg _
  have eq : e^2/2 * log 2 = deficit (μ.profile S T) := by
    unfold e
    rw [sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (deficit_nonneg μ S T)) hl.le)]
    field_simp
  have he' : e ≤ 1/250 := by
    apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_mul_le_mul_right _ hl
    linarith only [eq,hd]
  have step := frequency μ S T he he' eq.ge
  have all := no_crossing _ (cf_cont μ S) (cf_zero μ S) (by
    intro t h₁ h₂
    have hh := (step t h₁ h₂).2
    nlinarith)
  obtain ⟨a,ha⟩ := large_mass μ S (1-28*e) (by
    intro t
    have h := (step (t/2) (all _).le (all _).le).2
    rw [show 2*(t/2) = t by ring] at h
    linarith)
  obtain ⟨x,hx⟩ := large_mass μ (S-T) (1-16*e) (by
    intro t; linarith [(step t (all _).le (all _).le).1])
  refine ⟨(a,a-x),?_⟩
  have h : μ.mass S a + μ.mass (S-T) x ≤ 1 + μ.mass (fun i => (S i,T i)) (a,a-x) := by
    rw [← μ.E_const 1,μ.mass_E,μ.mass_E,μ.mass_E,← μ.E_add,← μ.E_add]
    apply μ.E_mono
    intro i
    simp only [Pi.sub_apply,Prod.mk.injEq]
    split_ifs <;> norm_num; omega
  linarith

end C3c.General
