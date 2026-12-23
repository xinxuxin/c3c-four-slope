module

public import C3c.LayerR.R4.Target

/-! Quotient of the target after reduction modulo each coordinate modulus. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.R4
open C3c.Classes C3c.Classes.FiniteNoise Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] {m K : ℕ}

def quotient (c : Ω → ℤ) (i : Fin m) (x : Ω × (Fin m → Pair K)) : ℤ :=
  (x.2 i).1.val - 2 * ((x.2 i).2.val : ℤ) + c x.1

lemma quotient_H (μ : Law Ω) (c : Ω → ℤ) (hc : ∀ a, -2 ≤ c a ∧ c a ≤ 0)
    (K : ℕ) (i : Fin m) :
    (independent μ (copies m (noise K))).H (quotient c i) ≤ G (5*(K/4)+1+1/12) := by
  apply integer_H _ _ (-(K:ℝ)/2-1)
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a, μ.p a * (5*((K:ℝ)/4)+1) := by
      apply sum_le_sum
      intro a _
      let t : ℝ := (c a : ℝ) + 1
      have ht : t^2 ≤ 1 := by
        have lo : (-2:ℝ) ≤ c a := by exact_mod_cast (hc a).1
        have hi : (c a : ℝ) ≤ 0 := by exact_mod_cast (hc a).2
        unfold t
        nlinarith
      let f := fun x : Pair K => (centered x.1 - 2 * centered x.2 + t)^2
      have he (x : Fin m → Pair K) :
          ((quotient c i (a,x) : ℝ) - (-(K:ℝ)/2-1))^2 = f (x i) := by
        simp only [quotient, f, centered, t]
        push_cast
        ring
      simp only [he, independent, mul_assoc, ← mul_sum]
      rw [copies_marginal _ i f]
      exact mul_le_mul_of_nonneg_left ((target_moment K t).trans_le
        (add_le_add le_rfl ht)) (μ.pos a).le
    _ = _ := by rw [← sum_mul, μ.total, one_mul]

variable (μ : Law Ω) (q : Fin m → ℕ) [hq : ∀ i, NeZero (q i)] (S T : Ω → Residue q)

def raw (i : Fin m) (a : Ω) : ℤ := (S a i).val - 2 * ((T a i).val : ℤ)

def carry (i : Fin m) (a : Ω) : ℤ := raw q S T i a / q i

omit [Fintype Ω] in
include hq in
lemma carry_range (i : Fin m) (a : Ω) : -2 ≤ carry q S T i a ∧ carry q S T i a ≤ 0 := by
  have hs := (S a i).val_lt
  have ht := (T a i).val_lt
  have hp : 0 < (q i : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (hq i).out
  unfold carry raw
  constructor
  · exact (Int.le_ediv_iff_mul_le hp).mpr (by omega)
  · have h := (Int.ediv_lt_iff_lt_mul (a := (S a i).val - 2 * ((T a i).val : ℤ))
      (b := 1) hp).mpr (by omega)
    omega

omit [Fintype Ω] in
include hq in
lemma target_decode (x : Ω × (Fin m → Pair K)) (i : Fin m) :
    (axis q S Prod.fst x - 2 • axis q T Prod.snd x) i =
      ((S x.1 i - 2 • T x.1 i).val : ℤ) + q i * quotient (carry q S T i) i x := by
  have he : (raw q S T i x.1 : ZMod (q i)) = S x.1 i - 2 • T x.1 i := by
    simp [raw, two_mul]
  rw [← he, ZMod.val_intCast, Int.emod_def]
  simp only [axis, Pi.sub_apply, Pi.add_apply, two_nsmul, quotient, carry, raw]
  ring

include hq in
lemma target_H (K : ℕ) :
    (rectangular μ q S T K).D ≤ (profile μ S T).D + m * G (5*(K/4)+1+1/12) := by
  let ρ := independent μ (copies m (noise K))
  let X := fun a => S a - 2 • T a
  let Q := fun (x : Ω × (Fin m → Pair K)) i => quotient (carry q S T i) i x
  have hQ : ρ.H Q ≤ m * G (5*(K/4)+1+1/12) := by
    refine (vector_H ρ Q).trans ?_
    have h := sum_le_sum (s := univ) fun i _ =>
      quotient_H μ (carry q S T i) (carry_range q S T i) K i
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  refine le_trans ?_ ((subadd ρ (fun x => X x.1) Q).trans
    (add_le_add (left_H μ _ X).le hQ))
  apply Law.mono
  intro x y h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  funext i
  rw [target_decode, target_decode]
  have he : S x.1 i - 2 • T x.1 i = S y.1 i - 2 • T y.1 i := congrFun hx i
  rw [he, show quotient (carry q S T i) i x = quotient (carry q S T i) i y from congrFun hy i]

end C3c.LayerR.R4
