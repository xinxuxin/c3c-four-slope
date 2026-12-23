module

public import C3c.General.GenDefs
public import C3c.General.RealDeficit
public import C3c.General.Sets

/-! Theorem 1.2 for finitely supported real laws and Corollary 10.5 for finite
sets of real numbers. The statements are those of `C3c.General.Statement` with
`ℝ` in place of `ℤ`. They are proved directly, by repeating the argument with
the characters of `ℝ`, and not by a reduction to the integer theorems. -/

@[expose] public section
noncomputable section
namespace C3c.General
open Finset

section Transfer
open scoped Classical

/-- Present a finite law on its positive-mass atoms. -/
def sample_gen {α : Type} (μ : Law α) : Cond292.Law μ.support where
  w i := μ.mass i.val
  pos i := μ.positive i.val i.property
  total := by rw [← attach_eq_univ, sum_attach μ.support μ.mass, μ.total]

lemma sample_H_gen {α A : Type} (μ : Law α) (f : α → A) :
    (sample_gen μ).H (fun i => f i.val) = H μ f * Real.log 2 := by
  have h (a) : (sample_gen μ).mass (fun i => f i.val) a = μ.prob f a := by
    unfold Cond292.Law.mass Law.prob
    rw [sum_filter,sum_filter,← attach_eq_univ]
    exact sum_attach μ.support (fun i => if f i = a then μ.mass i else 0)
  rw [μ.H_log,Cond292.Law.H,Cond292.Law.E]
  simp only [h,mul_neg,sum_neg_distrib]
  rw [← attach_eq_univ]
  exact congrArg Neg.neg (sum_attach μ.support (fun i => μ.mass i * Real.log (μ.prob f (f i))))

variable {G : Type} [AddCommGroup G] (μ : Law (G × G))

/-- The first coordinate on the sample space. -/
def S₀_gen (i : μ.support) : G := i.val.1

/-- The second coordinate on the sample space. -/
def T₀_gen (i : μ.support) : G := i.val.2

/-- The profile on the sample space, in nats, is the profile of the law, in bits,
times `log 2`. -/
lemma sample_profile_gen :
    let P := (sample_gen μ).profile (S₀_gen μ) (T₀_gen μ)
    P.d = (profile μ).D * Real.log 2 ∧ P.j = (profile μ).J * Real.log 2 ∧
      P.M = (profile μ).M * Real.log 2 := by
  refine ⟨?_,?_,?_⟩
  · have he : S₀_gen μ - 2 • T₀_gen μ = fun i => i.val.1 - 2 • i.val.2 := by
      funext i
      rw [Pi.sub_apply,Pi.smul_apply]
      rfl
    change (sample_gen μ).H (S₀_gen μ - 2 • T₀_gen μ) = _
    rw [he,sample_H_gen μ (fun z => z.1 - 2 • z.2)]
    rfl
  · change (sample_gen μ).H (fun i => i.val) = entropy μ * _
    rw [← μ.H_id]
    exact sample_H_gen μ id
  · simp only [Cond292.Profile.M,Cond292.Law.profile,Profile.M,profile,
      max_mul_of_nonneg _ _ log_two_pos.le]
    congr 2
    · exact sample_H_gen μ Prod.fst
    · exact sample_H_gen μ Prod.snd
    · exact sample_H_gen μ (fun i => i.1+i.2)
    · exact sample_H_gen μ (fun i => i.1-i.2)

lemma joint_range_gen :
    (profile μ).D ≤ (profile μ).J ∧ (profile μ).J ≤ 2*(profile μ).M := by
  have hs : H μ Prod.fst ≤ (profile μ).M := le_max_of_le_left (le_max_left _ _)
  have ht : H μ Prod.snd ≤ (profile μ).M := le_max_of_le_left (le_max_right _ _)
  change H μ (fun i => i.1-2 • i.2) ≤ entropy μ ∧ entropy μ ≤ _
  rw [← μ.H_id]
  refine ⟨μ.H_mono (fun i _ j _ h => by rw [show i = j from h]),?_⟩
  exact (μ.H_pair_le Prod.fst Prod.snd).trans (by linarith)

end Transfer

lemma sample_joint_real (μ : Law (ℝ × ℝ)) (hn : 2 ≤ N_gen μ) :
    (1 + ε (N_gen μ))*(profile μ).D + 3*(profile μ).J ≤ 7*(profile μ).M := by
  have hc : count_real (S₀_gen μ) (T₀_gen μ) = N_gen μ := by
    unfold count_real N_gen
    apply congrArg Finset.card
    ext x
    simp [S₀_gen,T₀_gen]
  have h := joint_bound_real (sample_gen μ) (S₀_gen μ) (T₀_gen μ) (hn.trans hc.ge)
  obtain ⟨hd,hj,hm⟩ := sample_profile_gen μ
  dsimp only at h
  rw [hc,hd,hj,hm] at h
  apply le_of_mul_le_mul_right _ log_two_pos
  linarith only [h]

/-- Theorem 1.2(a) for finitely supported real laws, in bits. -/
theorem theorem_1_2_a_real (μ : Law (ℝ × ℝ)) (hn : 2 ≤ N_gen μ) :
    (4 + ε (N_gen μ)) * (profile μ).D ≤ 7 * (profile μ).M := by
  linarith only [sample_joint_real μ hn,(joint_range_gen μ).1]

/-- The ratio form of Theorem 1.2(a) for real laws. -/
theorem theorem_1_2_ratio_real (μ : Law (ℝ × ℝ)) (hn : 2 ≤ N_gen μ)
    (hm : 0 < (profile μ).M) :
    (profile μ).D / (profile μ).M ≤ 7 / (4 + ε (N_gen μ)) := by
  rw [div_le_div_iff₀ hm (by linarith [epsilon_pos hn])]
  rw [mul_comm (profile μ).D]
  exact theorem_1_2_a_real μ hn

/-- Theorem 1.2(b) for real laws, including the amplified rate. -/
theorem theorem_1_2_b_real (μ : Law (ℝ × ℝ)) (hn : 2 ≤ N_gen μ)
    (hd : (profile μ).M < (profile μ).D) :
    let P := profile μ
    let κ := P.J - P.D
    0 ≤ κ ∧
    7 * (P.M - κ) ≥ (4 + ε (N_gen μ)) * (2 * P.D - P.J) + ε (N_gen μ) * κ ∧
    Φ P.M P.D P.J ≤ 7 / (4 + ε (N_gen μ)) := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := joint_range_gen μ
  have hk := sub_nonneg.mpr h₁
  have hε := epsilon_pos hn
  have h : 7 * ((profile μ).M - ((profile μ).J - (profile μ).D)) ≥
      (4 + ε (N_gen μ)) * (2 * (profile μ).D - (profile μ).J) +
      ε (N_gen μ) * ((profile μ).J - (profile μ).D) := by
    linarith only [sample_joint_real μ hn]
  refine ⟨hk,h,?_⟩
  unfold Φ
  rw [div_le_div_iff₀ (by linarith only [h₂,hd]) (by linarith only [hε])]
  linarith only [h,mul_nonneg hε.le hk]

section Sets
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The target `S - 2T`. -/
def target_gen (i : G × G) : G := i.1 - 2 • i.2

/-- Choose one edge per difference, then record it as (S,T)=(X+Y,Y). -/
lemma representatives_gen (E : Finset (G × G)) :
    ∃ R : Finset (G × G), R.image target_gen = E.image diff_gen ∧
      Set.InjOn target_gen (R : Set (G × G)) ∧ ∀ i ∈ R, (i.1-i.2,i.2) ∈ E := by
  let D := E.image diff_gen
  have ex (d : D) : ∃ z ∈ E, diff_gen z = d.val := mem_image.mp d.property
  choose z hz he using ex
  let f := fun d : D => ((z d).1 + (z d).2, (z d).2)
  have hf (d : D) : target_gen (f d) = d.val := by
    rw [← he d]
    simp only [target_gen,f,diff_gen,two_nsmul]
    abel
  refine ⟨univ.image f,?_,?_,?_⟩
  · ext d
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      rw [hf]
      exact mem_image.mp i.property
    · intro h
      let i : D := ⟨d,mem_image.mpr h⟩
      exact ⟨f i,⟨i,rfl⟩,hf i⟩
  · intro x hx y hy e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [hf,hf] at e
    exact congrArg f (Subtype.ext e)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simpa [f] using hz i

lemma representative_max_gen (A B : Finset G) (E R : Finset (G × G))
    (hE : E ⊆ A ×ˢ B) (hr : R.Nonempty) (hs : ∀ i ∈ R, (i.1-i.2,i.2) ∈ E) :
    (profile (Lower.uniform R hr)).M ≤ log₂ (size_gen A B E) := by
  simp only [Profile.M,profile,max_le_iff]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · apply Law.H_le_log _ (s := restrictedSum_gen E 1) _ (le_max_of_le_right (le_max_left _ _))
    exact fun i hi => mem_image.mpr ⟨_,hs i hi,by simp⟩
  · apply Law.H_le_log _ (s := B) _ (le_max_of_le_left (le_max_right _ _))
    exact fun i hi => (mem_product.mp (hE (hs i hi))).2
  · apply Law.H_le_log _ (s := restrictedSum_gen E 2) _ (le_max_of_le_right (le_max_right _ _))
    exact fun i hi => mem_image.mpr ⟨_,hs i hi,by simp only [two_zsmul]; abel⟩
  · apply Law.H_le_log _ (s := A) _ (le_max_of_le_left (le_max_left _ _))
    exact fun i hi => (mem_product.mp (hE (hs i hi))).1

end Sets

/-- Corollary 10.5 for finite sets of real numbers, in the original (X,Y) coordinates. -/
theorem corollary_10_5_real (A B : Finset ℝ) (G : Finset (ℝ × ℝ))
    (hG : G ⊆ A ×ˢ B) (hne : G.Nonempty) (hn : 2 ≤ (G.image diff_gen).card) :
    ((G.image diff_gen).card : ℝ) ≤
      (2 : ℝ) ^ (-(1:ℝ)/500000) * (size_gen A B G : ℝ) ^ ((7:ℝ)/4) := by
  obtain ⟨R,he,hi,hs⟩ := representatives_gen G
  have hr : R.Nonempty := by
    have h : (R.image target_gen).Nonempty := he.symm ▸ hne.image diff_gen
    exact Finset.image_nonempty.mp h
  let μ := Lower.uniform R hr
  have hN : N_gen μ = (G.image diff_gen).card := congrArg Finset.card he
  have hd : (profile μ).D = log₂ (G.image diff_gen).card := by
    have hh : H μ target_gen = log₂ R.card := μ.H_card_eq hi (by
      intro i hi
      change i ∈ R at hi
      simp [μ,Lower.uniform,hi])
    rw [← he,Finset.card_image_of_injOn hi]
    exact hh
  have hk : 0 < size_gen A B G := by
    obtain ⟨i,hi⟩ := hne
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨i.1,(Finset.mem_product.mp (hG hi)).1⟩)
      (le_max_of_le_left (le_max_left _ _))
  have h := theorem_1_2_a_real μ (hn.trans hN.ge)
  rw [hN,hd] at h
  exact set_exponent hn hk (h.trans (mul_le_mul_of_nonneg_left
    (representative_max_gen A B G R hG hr hs) (by norm_num)))

end C3c.General
