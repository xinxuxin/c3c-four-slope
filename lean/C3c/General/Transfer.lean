module

public import C3c.General.Deficit
public import C3c.Lower.Subadditivity

@[expose] public section
noncomputable section
namespace C3c.General
open Finset
open scoped Classical

variable (μ : Law (ℤ × ℤ))

/-- Present a finite law on its positive-mass atoms. -/
def sample : Cond292.Law μ.support where
  w i := μ.mass i.val
  pos i := μ.positive i.val i.property
  total := by rw [← attach_eq_univ, sum_attach μ.support μ.mass, μ.total]

lemma sample_H {A : Type} (f : ℤ × ℤ → A) :
    (sample μ).H (fun i => f i.val) = H μ f * Real.log 2 := by
  have h (a) : (sample μ).mass (fun i => f i.val) a = μ.prob f a := by
    unfold Cond292.Law.mass Law.prob
    rw [sum_filter,sum_filter,← attach_eq_univ]
    exact sum_attach μ.support (fun i => if f i = a then μ.mass i else 0)
  rw [μ.H_log,Cond292.Law.H,Cond292.Law.E]
  simp only [h,mul_neg,sum_neg_distrib]
  rw [← attach_eq_univ]
  exact congrArg Neg.neg (sum_attach μ.support (fun i => μ.mass i * Real.log (μ.prob f (f i))))

def S₀ (i : μ.support) := i.val.1
def T₀ (i : μ.support) := i.val.2

lemma sample_count : count (S₀ μ) (T₀ μ) = N μ := by
  unfold count N
  apply congrArg Finset.card
  ext x
  simp [S₀,T₀]

lemma sample_d :
    ((sample μ).profile (S₀ μ) (T₀ μ)).d = (profile μ).D * Real.log 2 := by
  rw [show ((sample μ).profile (S₀ μ) (T₀ μ)).d =
      (sample μ).H (S₀ μ - 2 • T₀ μ) from rfl]
  have he : S₀ μ - 2 • T₀ μ = fun i => i.val.1 - 2 • i.val.2 := by
    funext i
    rw [Pi.sub_apply,Pi.smul_apply]
    rfl
  rw [he,sample_H μ (fun z => z.1 - 2 • z.2)]
  rfl

lemma sample_j :
    ((sample μ).profile (S₀ μ) (T₀ μ)).j = (profile μ).J * Real.log 2 := by
  change (sample μ).H (fun i => i.val) = entropy μ * _
  rw [← μ.H_id]
  exact sample_H μ id

lemma sample_max :
    ((sample μ).profile (S₀ μ) (T₀ μ)).M = (profile μ).M * Real.log 2 := by
  simp only [Cond292.Profile.M,Cond292.Law.profile,Profile.M,profile,
    max_mul_of_nonneg _ _ log_two_pos.le]
  congr 2
  · exact sample_H μ Prod.fst
  · exact sample_H μ Prod.snd
  · exact sample_H μ (fun i => i.1+i.2)
  · exact sample_H μ (fun i => i.1-i.2)

lemma sample_joint (hn : 2 ≤ N μ) :
    (1 + ε (N μ))*(profile μ).D + 3*(profile μ).J ≤ 7*(profile μ).M := by
  have h := joint_bound (sample μ) (S₀ μ) (T₀ μ) (hn.trans (sample_count μ).ge)
  dsimp only at h
  rw [sample_count,sample_d,sample_j,sample_max] at h
  apply le_of_mul_le_mul_right _ log_two_pos
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc]
  exact h

lemma joint_range : (profile μ).D ≤ (profile μ).J ∧ (profile μ).J ≤ 2*(profile μ).M := by
  have hs : H μ Prod.fst ≤ (profile μ).M := le_max_of_le_left (le_max_left _ _)
  have ht : H μ Prod.snd ≤ (profile μ).M := le_max_of_le_left (le_max_right _ _)
  change H μ (fun i => i.1-2 • i.2) ≤ entropy μ ∧ entropy μ ≤ _
  rw [← μ.H_id]
  refine ⟨μ.H_mono (fun i _ j _ h => by rw [show i = j from h]),?_⟩
  exact (μ.H_pair_le Prod.fst Prod.snd).trans (by linarith)

end C3c.General
