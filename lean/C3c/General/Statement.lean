module

public import C3c.General.Transfer
public import C3c.General.Sets

@[expose] public section

namespace C3c.General

/-- Theorem 1.2(a), in bits. -/
theorem theorem_1_2_a (μ : Law (ℤ × ℤ)) (hn : 2 ≤ N μ) :
    (4 + ε (N μ)) * (profile μ).D ≤ 7 * (profile μ).M := by
  linarith only [sample_joint μ hn,(joint_range μ).1]

/-- The ratio form of Theorem 1.2(a). -/
theorem theorem_1_2_ratio (μ : Law (ℤ × ℤ)) (hn : 2 ≤ N μ) (hm : 0 < (profile μ).M) :
    (profile μ).D / (profile μ).M ≤ 7 / (4 + ε (N μ)) := by
  rw [div_le_div_iff₀ hm (by linarith [epsilon_pos hn])]
  rw [mul_comm (profile μ).D]
  exact theorem_1_2_a μ hn

/-- Theorem 1.2(b), including the amplified rate. -/
theorem theorem_1_2_b (μ : Law (ℤ × ℤ)) (hn : 2 ≤ N μ) (hd : (profile μ).M < (profile μ).D) :
    let P := profile μ
    let κ := P.J - P.D
    0 ≤ κ ∧
    7 * (P.M - κ) ≥ (4 + ε (N μ)) * (2 * P.D - P.J) + ε (N μ) * κ ∧
    Φ P.M P.D P.J ≤ 7 / (4 + ε (N μ)) := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := joint_range μ
  have hk := sub_nonneg.mpr h₁
  have hε := epsilon_pos hn
  have h : 7 * ((profile μ).M - ((profile μ).J - (profile μ).D)) ≥
      (4 + ε (N μ)) * (2 * (profile μ).D - (profile μ).J) +
      ε (N μ) * ((profile μ).J - (profile μ).D) := by
    linarith only [sample_joint μ hn]
  refine ⟨hk,h,?_⟩
  unfold Φ
  rw [div_le_div_iff₀ (by linarith only [h₂,hd]) (by linarith only [hε])]
  linarith only [h,mul_nonneg hε.le hk]

/-- Corollary 10.5 in the original (X,Y) coordinates. -/
theorem corollary_10_5 (A B : Finset ℤ) (G : Finset (ℤ × ℤ))
    (hG : G ⊆ A ×ˢ B) (hne : G.Nonempty) (hn : 2 ≤ (G.image diff).card) :
    ((G.image diff).card : ℝ) ≤ (2 : ℝ) ^ (-(1:ℝ)/500000) * (size A B G : ℝ) ^ ((7:ℝ)/4) := by
  obtain ⟨R,he,hi,hs⟩ := representatives G
  have hr : R.Nonempty := by
    have h : (R.image target).Nonempty := he.symm ▸ hne.image diff
    exact Finset.image_nonempty.mp h
  let μ := Lower.uniform R hr
  have hN : N μ = (G.image diff).card := congrArg Finset.card he
  have hd : (profile μ).D = log₂ (G.image diff).card := by
    have hh : H μ target = log₂ R.card := μ.H_card_eq hi (by
      intro i hi
      change i ∈ R at hi
      simp [μ,Lower.uniform,hi])
    rw [← he,Finset.card_image_of_injOn hi]
    exact hh
  have hk : 0 < size A B G := by
    obtain ⟨i,hi⟩ := hne
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨i.1,(Finset.mem_product.mp (hG hi)).1⟩)
      (le_max_of_le_left (le_max_left _ _))
  have h := theorem_1_2_a μ (hn.trans hN.ge)
  rw [hN,hd] at h
  exact set_exponent hn hk (h.trans (mul_le_mul_of_nonneg_left
    (representative_max A B G R hG hr hs) (by norm_num)))

end C3c.General
