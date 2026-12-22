module

public import C3c.General.Atom
public import C3c.General.Split
public import C3c.Cond292.Uniform

@[expose] public section
noncomputable section
namespace C3c.General
open Finset Real
open scoped Classical

variable {Ω : Type} [Fintype Ω] (μ : Cond292.Law Ω) (S T : Ω → ℤ)

lemma weighted_rows (a b : ℤ) (hne : ∀ i, (S i,T i) ≠ (a,b)) :
    5 ≤ 2*changeProb μ S a + 2*changeProb μ T b +
      changeProb μ (S+T) (a+b) + 2*changeProb μ (S-T) (a-b) := by
  simp only [changeProb_E,← μ.E_mul,← μ.E_add]
  rw [← μ.E_const 5]
  exact μ.E_mono fun i => rows _ _ _ _ (hne i)

variable (R : Ω → Bool)

lemma card_int (f : Ω → ℤ) :
    μ.H f ≤ log (univ.image f).card := by
  have h := μ.H_card f
  rw [Subsingleton.elim (fun a b : ℤ => Classical.propDecidable (a = b)) Int.instDecidableEq] at h
  exact h

lemma split_upper {A : Type} (Y : Ω → A) (y : A) (hy : ∀ i, R i = false → Y i = y)
    (h : 0 < μ.mass R true) :
    μ.H Y ≤ binEntropy (μ.mass R true) +
      μ.mass R true * (tailLaw μ R h).H (fun i => Y i.val) := by
  rw [← split_H μ R h Y y hy]
  exact μ.H_le fun _ _ e => congrArg Prod.snd e

set_option maxHeartbeats 500000 in
/-- G9–G10. Apply weighted KT on the normalized tail. Each positive
coefficient keeps its binary information gain. The target and the joint
cost at most one and three copies of the entropy of R, respectively. -/
lemma concentrated (a b : ℤ) (hr : ∀ i, R i = false ↔ (S i,T i) = (a,b))
    (h : 0 < μ.mass R true) (h' : μ.mass R true ≤ 1/5) :
    binEntropy (μ.mass R true)/20 ≤ deficit (μ.profile S T) := by
  let ν := tailLaw μ R h
  let U := fun i : Tail R => S i.val
  let V := fun i : Tail R => T i.val
  let p := μ.mass R true
  have hs i hi := (Prod.mk.inj ((hr i).mp hi)).1
  have ht i hi := (Prod.mk.inj ((hr i).mp hi)).2
  have s := test_split μ R h S a hs
  have t := test_split μ R h T b ht
  have u := test_split μ R h (S+T) (a+b) (fun i hi => congrArg₂ (· + ·) (hs i hi) (ht i hi))
  have v := test_split μ R h (S-T) (a-b) (fun i hi => congrArg₂ (· - ·) (hs i hi) (ht i hi))
  have d := split_upper μ R (S-2 • T) (a-2 • b) (fun i hi => by
    simp only [Pi.sub_apply,Pi.smul_apply,hs i hi,ht i hi]) h
  have j := split_upper μ R (fun i => (S i,T i)) (a,b) (fun i => (hr i).mp) h
  have w := weighted_rows ν U V a b (by
    intro i eq
    have hh := (hr i.val).mpr eq
    exact Bool.false_ne_true (hh.symm.trans i.property))
  have g := gain_weighted h h' (changeProb_mem ν U a) (changeProb_mem ν V b)
    (changeProb_mem ν (U+V) (a+b)) (changeProb_mem ν (U-V) (a-b)) w
  have k := mul_nonneg h.le (deficit_nonneg ν U V)
  dsimp only [deficit,Cond292.Law.profile,U,V,ν,Pi.add_def,Pi.sub_def,Pi.smul_def] at *
  linarith only [s,t,u,v,d,j,g,k]

lemma target_split (a b : ℤ) (hr : ∀ i, R i = false ↔ (S i,T i) = (a,b))
    (h : 0 < μ.mass R true) :
    μ.H (S-2 • T) ≤ binEntropy (μ.mass R true) +
      μ.mass R true * log (univ.image (S-2 • T)).card := by
  let D := S-2 • T
  let ν := tailLaw μ R h
  let f : Tail R → ℤ := fun i => D i.val
  have hi : univ.image f ⊆ univ.image D := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem D (mem_univ _)
  have hn : (univ.image f).Nonempty := by
    by_contra! hh
    have he : (univ : Finset (Tail R)) = ∅ := by simpa using hh
    have := ν.total
    rw [he,sum_empty] at this
    exact zero_ne_one this
  refine (split_upper μ R D (a-2 • b) (fun i hi => ?_) h).trans ?_
  · obtain ⟨hs,ht⟩ := Prod.mk.inj ((hr i).mp hi)
    simp only [D,Pi.sub_apply,Pi.smul_apply,hs,ht]
  exact add_le_add_right (mul_le_mul_of_nonneg_left ((card_int ν f).trans
    (log_le_log (by exact_mod_cast card_pos.mpr hn) (by exact_mod_cast card_le_card hi))) h.le) _

end C3c.General
