module

public import C3c.LayerR.R4.Entropy
public import Mathlib.Data.Nat.Choose.Vandermonde

/-! The binomial convolution and reflection identities on one coordinate. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.R4
open C3c.Classes C3c.Classes.FiniteNoise Finset
open scoped Classical

variable {K : ℕ}

def addIndex (x : Pair K) : Fin (2*K+1) := ⟨x.1.val+x.2.val, by omega⟩

lemma add_mass (k : Fin (2*K+1)) : (noise K).mass addIndex k = (binom (2*K)).p k := by
  simp only [Law.mass, noise, independent, binom, p]
  have hc : ((2*K).choose k : ℝ) = ∑ ab ∈ antidiagonal k.val,
      (K.choose ab.1 : ℝ) * (K.choose ab.2 : ℝ) := by
    exact_mod_cast ((congrArg (fun n : ℕ => n.choose k.val) (two_mul K)).trans
      (Nat.add_choose_eq K K k.val))
  rw [hc, sum_div]
  refine sum_bij_ne_zero (fun x _ _ => (x.1.val, x.2.val)) ?_ ?_ ?_ ?_
  · intro x _ hx
    have h : addIndex x = k := by by_contra he; simp [he] at hx
    exact Finset.mem_antidiagonal.mpr (congrArg Fin.val h)
  · intro x _ _ y _ _ h
    exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
  · rintro ⟨a,b⟩ hab hn
    have ha : a ≤ K := by
      by_contra! h
      simp [Nat.choose_eq_zero_of_lt h] at hn
    have hb : b ≤ K := by
      by_contra! h
      simp [Nat.choose_eq_zero_of_lt h] at hn
    let x : Pair K := (⟨a,by omega⟩,⟨b,by omega⟩)
    have he : addIndex x = k := Fin.ext (Finset.mem_antidiagonal.mp hab)
    refine ⟨x, mem_univ _, ?_, rfl⟩
    rw [ite_eq_left he]
    exact (mul_pos (p_pos ha) (p_pos hb)).ne'
  · intro x _ hx
    have he : addIndex x = k := by by_contra h; simp [h] at hx
    rw [ite_eq_left he, show (2:ℝ)^(2*K) = 2^K*2^K by rw [two_mul, pow_add], div_mul_div_comm]

lemma plus_H (K : ℕ) :
    (noise K).H (fun x => (x.1.val : ℤ) + x.2.val) = (binom (2*K)).H id := by
  refine ((noise K).equiv (Y := addIndex) ?_).trans ?_
  · intro i j
    rw [Fin.ext_iff]
    simp only [addIndex]
    omega
  rw [Law.H_eq, Law.H_eq]
  simp only [add_mass]
  have hm (i : Fin (2*K+1)) : (binom (2*K)).mass id i = (binom (2*K)).p i := by
    unfold Law.mass
    rw [sum_eq_single i]
    · simp
    · intro b _ h
      simp [h]
    · simp
  simp only [hm]

lemma reflected (K : ℕ) (f : Pair K → ℤ) :
    (noise K).H (fun x => f (x.1,x.2.rev)) = (noise K).H f := by
  let e : Equiv.Perm (Pair K) := Equiv.prodCongr (Equiv.refl _) Fin.revPerm
  have hp (x) : (noise K).p x = (noise K).p (e x) := by
    change p K x.1 * p K x.2 = p K x.1 * p K x.2.rev
    rw [p, p, p, Fin.val_rev, show K+1-(x.2.val+1) = K-x.2.val by omega,
      Nat.choose_symm (by omega : x.2.val ≤ K)]
  have hm (z) : (noise K).mass (fun x => f (e x)) z = (noise K).mass f z := by
    apply Fintype.sum_equiv e
    intro x
    rw [hp x]
  change (noise K).H (fun x => f (e x)) = _
  unfold Law.H
  apply Fintype.sum_equiv e
  intro x
  rw [hm, hp x]

lemma minus_H (K : ℕ) :
    (noise K).H (fun x => (x.1.val : ℤ) - x.2.val) = (binom (2*K)).H id := by
  refine Eq.trans ?_ ((reflected K (fun x => (x.1.val : ℤ) + x.2.val)).trans (plus_H K))
  apply Law.equiv
  intro x y
  simp only [Fin.val_rev]
  omega

end C3c.LayerR.R4
