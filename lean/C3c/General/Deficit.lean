module

public import C3c.General.Concentration

@[expose] public section
noncomputable section
namespace C3c.General
open Finset Real

lemma log_two_pos : (0:ℝ) < log 2 := log_pos (by norm_num)

lemma log_card {n : ℕ} (hn : 2 ≤ n) : log 2 ≤ log n :=
  log_le_log (by norm_num) (by exact_mod_cast hn)

lemma epsilon_eq (n : ℕ) : ε n = log 2 / (125000 * log n) := by
  unfold ε log₂
  rw [← mul_div_assoc,div_div_eq_mul_div,one_mul]

lemma epsilon_pos {n : ℕ} (hn : 2 ≤ n) : 0 < ε n := by
  rw [epsilon_eq]
  exact div_pos log_two_pos (mul_pos (by norm_num) (log_two_pos.trans_le (log_card hn)))

lemma binary_lower {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/5) : p * log 2 ≤ binEntropy p := by
  have h := strictConcave_binEntropy.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num) (show (2:ℝ)⁻¹ ∈ Set.Icc 0 1 by norm_num)
    (show 0 ≤ 1-2*p by linarith) (show 0 ≤ 2*p by linarith) (by ring)
  simp only [smul_eq_mul,binEntropy_zero,binEntropy_two_inv,mul_zero,zero_add,
    show 2*p*2⁻¹ = p by ring] at h
  linarith only [h,mul_pos hp log_two_pos]

lemma small_case {p d Δ : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hp : 0 < p) (hp' : p ≤ 1/5) (hg : binEntropy p / 20 ≤ Δ)
    (hd : d ≤ binEntropy p + p*log n) : ε n * d ≤ Δ := by
  have hl := log_card hn
  have hn' := log_two_pos.trans_le hl
  have hb := binEntropy_pos hp (by linarith)
  rw [epsilon_eq,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hd log_two_pos.le,
    mul_le_mul_of_nonneg_right hl hb.le,
    mul_le_mul_of_nonneg_right (binary_lower hp hp') hn'.le,
    mul_le_mul_of_nonneg_right hg hn'.le,mul_pos hb hn']

variable {Ω : Type} [Fintype Ω] (μ : Cond292.Law Ω) (S T : Ω → ℤ)

def count := (univ.image (S-2 • T)).card

/-- G11. If there are at least two targets then the complementary law
exists even when the chosen heavy atom has the largest possible mass. -/
lemma deficit_bound (hn : 2 ≤ count S T) :
    ε (count S T) * (μ.profile S T).d ≤ deficit (μ.profile S T) := by
  have hd : (μ.profile S T).d ≤ log (count S T) := card_int μ _
  by_cases h : deficit (μ.profile S T) < log 2 / 125000
  · obtain ⟨⟨a,b⟩,ha⟩ := heavy μ S T h
    let R := changed (fun i => (S i,T i)) (a,b)
    have hr (i) : R i = false ↔ (S i,T i) = (a,b) := by simp [R,changed]
    have he : μ.mass R false = μ.mass (fun i => (S i,T i)) (a,b) := by
      rw [μ.mass_E,μ.mass_E]
      simp_rw [hr]
    rw [false_mass] at he
    have hp : 0 < μ.mass R true := by
      by_contra! hh
      have hall (i) : (S i,T i) = (a,b) := by
        apply (hr i).mp
        cases hi : R i with
        | false => rfl
        | true =>
          have hm := μ.mass_pos R i
          rw [hi] at hm
          exact (hh.not_gt hm).elim
      have hi : univ.image (S-2 • T) ⊆ {a-2 • b} := by
        intro z hz
        obtain ⟨i,_,rfl⟩ := mem_image.mp hz
        obtain ⟨hs,ht⟩ := Prod.mk.inj (hall i)
        simp only [mem_singleton,Pi.sub_apply,Pi.smul_apply,hs,ht]
      have hc := card_le_card hi
      rw [card_singleton] at hc
      exact (by decide : ¬ (2:ℕ) ≤ 1) (hn.trans hc)
    have hp' : μ.mass R true ≤ 1/5 := by linarith
    exact small_case hn hp hp' (concentrated μ S T R a b hr hp hp')
      (target_split μ S T R a b hr hp)
  · refine (mul_le_mul_of_nonneg_left hd (epsilon_pos hn).le).trans ?_
    have hl := log_two_pos.trans_le (log_card hn)
    rw [epsilon_eq,show log 2 / (125000 * log (count S T)) * log (count S T) =
      log 2 / 125000 by field_simp]
    exact le_of_not_gt h

/-- The complete weighted bound, with joint entropy still present. -/
lemma joint_bound (hn : 2 ≤ count S T) :
    let P := μ.profile S T
    (1 + ε (count S T))*P.d + 3*P.j ≤ 7*P.M := by
  let P := μ.profile S T
  have h := deficit_bound μ S T hn
  change (1 + ε (count S T))*P.d + 3*P.j ≤ 7*P.M
  change ε (count S T)*P.d ≤ 2*P.s + 2*P.t + P.p + 2*P.q - P.d - 3*P.j at h
  have hs : P.s ≤ P.M := le_max_of_le_left (le_max_left _ _)
  have ht : P.t ≤ P.M := le_max_of_le_left (le_max_right _ _)
  have hu : P.p ≤ P.M := le_max_of_le_right (le_max_left _ _)
  have hv : P.q ≤ P.M := le_max_of_le_right (le_max_right _ _)
  linarith

lemma finite_bound (hn : 2 ≤ count S T) :
    (4 + ε (count S T))*(μ.profile S T).d ≤ 7*(μ.profile S T).M := by
  have h := joint_bound μ S T hn
  dsimp only at h
  linarith [μ.target_le_joint S T]

end C3c.General
