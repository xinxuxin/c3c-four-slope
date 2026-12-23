module

public import C3c.LayerR.R4.Entropy

/-! The target quotient is an integer random variable. Center the carry at
−1, so its squared displacement is at most one even before conditioning. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.R4
open C3c.Classes C3c.Classes.FiniteNoise Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] {m K : ℕ}

lemma integer_H (μ : Law Ω) (X : Ω → ℤ) (c v : ℝ)
    (hv : ∑ i, μ.p i * ((X i : ℝ) - c)^2 ≤ v) :
    μ.H X ≤ G (v+1/12) := by
  let Y := Set.rangeFactorization X
  let ν : Law (Set.range X) :=
    { p := μ.mass Y
      pos := fun y => by
        obtain ⟨i,rfl⟩ := Set.rangeFactorization_surjective y
        exact μ.mass_pos Y i
      total := μ.total_mass Y }
  have hy : μ.H X = μ.H Y := μ.equiv fun i j => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  apply le_of_mul_le_mul_right _ h₂
  rw [hy, μ.H_eq, sum_mul]
  have he (y) : μ.mass Y y * -log₂ (μ.mass Y y) * Real.log 2 =
      ν.p y * -Real.log (ν.p y) := by
    change ν.p y * -(Real.log (ν.p y) / Real.log 2) * Real.log 2 = _
    field_simp
  simp only [he]
  apply entropy_upper ν (fun y => (y.val : ℝ)-c)
  · intro y z h
    rw [Set.disjoint_left]
    rintro t ⟨h₁,h₂'⟩ ⟨h₃,h₄⟩
    rcases lt_or_gt_of_ne (show y.val ≠ z.val from fun e => h (Subtype.ext e)) with l|l
    · have : (y.val:ℝ)+1 ≤ z.val := by exact_mod_cast (show y.val+1 ≤ z.val by omega)
      linarith
    · have : (z.val:ℝ)+1 ≤ y.val := by exact_mod_cast (show z.val+1 ≤ y.val by omega)
      linarith
  · exact (μ.mass_sum Y (fun y => ((y.val:ℝ)-c)^2)).trans_le hv

def centered (a : Fin (K+1)) : ℝ := (a.val:ℝ) - K/2

lemma centered_mean (K : ℕ) : ∑ a, (binom K).p a * centered a = 0 := by
  let f := fun a => (binom K).p a * centered a
  have h (a : Fin (K+1)) : f (Fin.revPerm a) = -f a := by
    change p K a.rev * centered a.rev = -(p K a * centered a)
    have ha : a.rev.val = K - a.val := by rw [Fin.val_rev]; omega
    have hl : a.val ≤ K := by omega
    unfold centered p
    rw [ha, Nat.choose_symm hl, Nat.cast_sub hl]
    ring
  have e := Equiv.sum_comp Fin.revPerm f
  simp only [h, sum_neg_distrib] at e
  change ∑ a, f a = 0
  linarith only [e]

lemma moment_shift (K : ℕ) (u t : ℝ) :
    ∑ a, (binom K).p a * (u * centered a + t)^2 = u^2 * (K/4) + t^2 := by
  have e (a) : (binom K).p a * (u * centered a + t)^2 =
      u^2 * ((binom K).p a * (centered a)^2) +
      (2*u*t) * ((binom K).p a * centered a) + (binom K).p a * t^2 := by ring
  have v : ∑ a, (binom K).p a * (centered a)^2 = (K:ℝ)/4 := variance K
  simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul, centered_mean, v, Law.total]
  ring

lemma target_moment (K : ℕ) (t : ℝ) :
    ∑ x, (noise K).p x * (centered x.1 - 2 * centered x.2 + t)^2 =
      5 * (K/4) + t^2 := by
  rw [Fintype.sum_prod_type]
  have e (a b : Fin (K+1)) : (noise K).p (a,b) * (centered a - 2 * centered b + t)^2 =
      (binom K).p a * ((binom K).p b * (-2 * centered b + (1 * centered a + t))^2) := by
    change (binom K).p a * (binom K).p b * _ = _
    ring
  simp only [e, ← mul_sum, moment_shift, mul_add, sum_add_distrib]
  rw [← sum_mul, Law.total]
  ring

end C3c.LayerR.R4
