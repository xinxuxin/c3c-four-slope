module

public import C3c.LayerR.R4.Defs

@[expose] public section
noncomputable section
namespace C3c.LayerR.R4
open C3c.Classes C3c.Classes.FiniteNoise Finset
open scoped Classical

variable {Ω A B C E : Type} [Fintype Ω] {m : ℕ}

lemma copies_marginal (μ : Law Ω) (i : Fin m) (f : Ω → ℝ) :
    ∑ x, (copies m μ).p x * f (x i) = ∑ x, μ.p x * f x := by
  let g := fun j : Fin m => fun a => μ.p a * (if i = j then f a else 1)
  have h (j) : ∑ a, g j a = if i = j then ∑ a, μ.p a * f a else 1 := by
    by_cases hj : i = j <;> simp [g, hj, μ.total]
  simpa only [h, g, prod_mul_distrib, prod_ite_eq, mem_univ, ite_true, copies] using
    (Fintype.prod_sum g).symm

lemma copies_mass (μ : Law Ω) (X : Ω → A) (y : Fin m → A) :
    (copies m μ).mass (fun x i => X (x i)) y = ∏ i, μ.mass X (y i) := by
  unfold Law.mass
  rw [Fintype.prod_sum (fun i a => if X a = y i then μ.p a else 0)]
  apply sum_congr rfl
  intro x _
  by_cases h : (fun i => X (x i)) = y
  · subst y
    simp [copies]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

lemma copies_H (μ : Law Ω) (X : Ω → A) (m : ℕ) :
    (copies m μ).H (fun x i => X (x i)) = m * μ.H X := by
  have cost (x : Fin m → Ω) :
      -log₂ ((copies m μ).mass (fun y i => X (y i)) (fun i => X (x i))) =
        ∑ i, -log₂ (μ.mass X (X (x i))) := by
    rw [copies_mass]
    simp only [log₂, Real.log_prod (fun i _ => (μ.mass_pos X (x i)).ne'),
      sum_div, sum_neg_distrib]
  unfold Law.H
  simp only [cost, mul_sum]
  rw [sum_comm]
  simp only [copies_marginal μ _ (fun a => -log₂ (μ.mass X (X a))),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]

lemma tensor_H [Fintype A] (μ : Law Ω) (ν : Law A) (X : Ω → B) (Y : A → C) :
    (independent μ ν).H (fun x => (X x.1, Y x.2)) = μ.H X + ν.H Y := by
  have h (b c) : (independent μ ν).mass (fun x => (X x.1, Y x.2)) (b,c) =
      μ.mass X b * ν.mass Y c := by
    simp only [Law.mass, independent, Fintype.sum_prod_type, Prod.mk.injEq]
    rw [sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hx : X i = b <;> simp [hx, mul_ite]
  simp only [Law.H, h, log₂, Real.log_mul (μ.mass_pos X _).ne' (ν.mass_pos Y _).ne',
    add_div, neg_add]
  simp only [independent, Fintype.sum_prod_type, mul_add, sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [← sum_mul, ← mul_sum, ν.total, mul_one]
  · simp only [mul_assoc, ← mul_sum, ← sum_mul, μ.total, one_mul]

lemma left_H [Fintype A] (μ : Law Ω) (ν : Law A) (X : Ω → B) :
    (independent μ ν).H (fun x => X x.1) = μ.H X := by
  have h : ν.H (fun _ => ()) = 0 := by simp [Law.H, Law.mass, ν.total, log₂]
  simpa only [h, add_zero] using
    ((independent μ ν).equiv (X := fun x => X x.1)
      (Y := fun x => (X x.1, ())) (by simp)).trans (tensor_H μ ν X (fun _ => ()))

lemma right_H [Fintype A] (μ : Law Ω) (ν : Law A) (Y : A → B) :
    (independent μ ν).H (fun x => Y x.2) = ν.H Y := by
  have h : μ.H (fun _ => ()) = 0 := by simp [Law.H, Law.mass, μ.total, log₂]
  simpa only [h, zero_add] using
    ((independent μ ν).equiv (X := fun x => Y x.2)
      (Y := fun x => ((), Y x.2)) (by simp)).trans (tensor_H μ ν (fun _ => ()) Y)

/-- Use the finite ranges when the ambient groups are infinite. -/
lemma submod (μ : Law Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C)
    (hx : ∀ i j, X i = X j → Z i = Z j) (hy : ∀ i j, Y i = Y j → Z i = Z j) :
    μ.H (fun i => (X i, Y i)) + μ.H Z ≤ μ.H X + μ.H Y := by
  let U := Set.rangeFactorization X
  let V := Set.rangeFactorization Y
  have hu (i j) : U i = U j ↔ X i = X j := Subtype.ext_iff
  have hv (i j) : V i = V j ↔ Y i = Y j := Subtype.ext_iff
  rw [← μ.equiv hu, ← μ.equiv hv, μ.equiv (Y := fun i => (U i,V i))
    (X := fun i => (X i,Y i)) (by simp only [Prod.mk.injEq, hu, hv, implies_true])]
  exact μ.submod Z (fun i j e => hx i j ((hu i j).mp e))
    (fun i j e => hy i j ((hv i j).mp e))

lemma subadd (μ : Law Ω) (X : Ω → A) (Y : Ω → B) :
    μ.H (fun i => (X i, Y i)) ≤ μ.H X + μ.H Y := by
  have h := submod μ X Y (fun _ => ()) (by simp) (by simp)
  have hz : μ.H (fun _ => ()) = 0 := by simp [Law.H, Law.mass, μ.total, log₂]
  simpa only [hz, add_zero] using h

lemma vector_H (μ : Law Ω) (X : Ω → Fin m → ℤ) :
    μ.H X ≤ ∑ i, μ.H (fun x => X x i) := by
  let part := fun (s : Finset (Fin m)) (x : Ω) (i : Fin m) => if i ∈ s then X x i else 0
  suffices ∀ s, μ.H (part s) ≤ ∑ i ∈ s, μ.H (fun x => X x i) by
    simpa [part] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [part, Law.H, Law.mass, μ.total, log₂]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    refine le_trans ?_ ((subadd μ (fun x => X x i) (part s)).trans
      (add_le_add le_rfl ih))
    apply μ.mono
    intro x y h
    obtain ⟨he,hs⟩ := Prod.mk.inj h
    funext j
    by_cases e : j = i
    · subst j
      simp [part, he]
    · simpa [part, e] using congrFun hs j

end C3c.LayerR.R4
