module

public import C3c.General.RealAtom
public import C3c.General.Deficit

/-! G8–G11 for real random variables: the deficit near an atom, and the lower
bound for the deficit in terms of the number of targets. -/

@[expose] public section
noncomputable section
namespace C3c.General
open Finset Real
open scoped Classical

/-- G8 over `ℝ`. A different real pair can agree in at most one test. -/
lemma rows_real (s t a b : ℝ) (h : (s,t) ≠ (a,b)) :
    (5:ℝ) ≤ 2*(if s = a then 0 else 1) + 2*(if t = b then 0 else 1) +
      (if s+t = a+b then 0 else 1) + 2*(if s-t = a-b then 0 else 1) := by
  have key (h₁ : s = a) (h₂ : t = b) : False := h (Prod.ext h₁ h₂)
  split_ifs with h₁ h₂ h₃ h₄ <;> norm_num <;>
    exact key (by linarith) (by linarith)

variable {Ω : Type} [Fintype Ω] (μ : Cond292.Law Ω)

lemma changeProb_E_real (Y : Ω → ℝ) (y : ℝ) :
    changeProb μ Y y = μ.E (fun i => if Y i = y then 0 else 1) := by
  rw [changeProb, μ.mass_E]
  simp [changed]

variable (S T : Ω → ℝ)

lemma weighted_rows_real (a b : ℝ) (hne : ∀ i, (S i,T i) ≠ (a,b)) :
    5 ≤ 2*changeProb μ S a + 2*changeProb μ T b +
      changeProb μ (S+T) (a+b) + 2*changeProb μ (S-T) (a-b) := by
  simp only [changeProb_E_real,← μ.E_mul,← μ.E_add]
  rw [← μ.E_const 5]
  exact μ.E_mono fun i => rows_real _ _ _ _ (hne i)

variable (R : Ω → Bool)

lemma card_real (f : Ω → ℝ) :
    μ.H f ≤ log (univ.image f).card := by
  convert μ.H_card f

/-- G9–G10 over `ℝ`. If the pair equals `(a,b)` with probability `1-p`,
`0 < p ≤ 1/5`, then the deficit is at least `h(p)/20`. -/
lemma concentrated_real (a b : ℝ) (hr : ∀ i, R i = false ↔ (S i,T i) = (a,b))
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
  have w := weighted_rows_real ν U V a b (by
    intro i eq
    have hh := (hr i.val).mpr eq
    exact Bool.false_ne_true (hh.symm.trans i.property))
  have g := gain_weighted h h' (changeProb_mem ν U a) (changeProb_mem ν V b)
    (changeProb_mem ν (U+V) (a+b)) (changeProb_mem ν (U-V) (a-b)) w
  have k := mul_nonneg h.le (deficit_nonneg ν U V)
  dsimp only [deficit,Cond292.Law.profile,U,V,ν,Pi.add_def,Pi.sub_def,Pi.smul_def] at *
  linarith only [s,t,u,v,d,j,g,k]

lemma target_split_real (a b : ℝ) (hr : ∀ i, R i = false ↔ (S i,T i) = (a,b))
    (h : 0 < μ.mass R true) :
    μ.H (S-2 • T) ≤ binEntropy (μ.mass R true) +
      μ.mass R true * log (univ.image (S-2 • T)).card := by
  let D := S-2 • T
  let ν := tailLaw μ R h
  let f : Tail R → ℝ := fun i => D i.val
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
  exact add_le_add_right (mul_le_mul_of_nonneg_left ((card_real ν f).trans
    (log_le_log (by exact_mod_cast card_pos.mpr hn) (by exact_mod_cast card_le_card hi))) h.le) _

/-- The number of values of `S - 2T`. -/
def count_real := (univ.image (S-2 • T)).card

/-- G11 over `ℝ`. -/
lemma deficit_bound_real (hn : 2 ≤ count_real S T) :
    ε (count_real S T) * (μ.profile S T).d ≤ deficit (μ.profile S T) := by
  have hd : (μ.profile S T).d ≤ log (count_real S T) := card_real μ _
  by_cases h : deficit (μ.profile S T) < log 2 / 125000
  · obtain ⟨⟨a,b⟩,ha⟩ := heavy_real μ S T h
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
    exact small_case hn hp hp' (concentrated_real μ S T R a b hr hp hp')
      (target_split_real μ S T R a b hr hp)
  · refine (mul_le_mul_of_nonneg_left hd (epsilon_pos hn).le).trans ?_
    have hl := log_two_pos.trans_le (log_card hn)
    rw [epsilon_eq,show log 2 / (125000 * log (count_real S T)) * log (count_real S T) =
      log 2 / 125000 by field_simp]
    exact le_of_not_gt h

/-- The complete weighted bound over `ℝ`, with joint entropy still present. -/
lemma joint_bound_real (hn : 2 ≤ count_real S T) :
    let P := μ.profile S T
    (1 + ε (count_real S T))*P.d + 3*P.j ≤ 7*P.M := by
  let P := μ.profile S T
  have h := deficit_bound_real μ S T hn
  change (1 + ε (count_real S T))*P.d + 3*P.j ≤ 7*P.M
  change ε (count_real S T)*P.d ≤ 2*P.s + 2*P.t + P.p + 2*P.q - P.d - 3*P.j at h
  have hs : P.s ≤ P.M := le_max_of_le_left (le_max_left _ _)
  have ht : P.t ≤ P.M := le_max_of_le_left (le_max_right _ _)
  have hu : P.p ≤ P.M := le_max_of_le_right (le_max_left _ _)
  have hv : P.q ≤ P.M := le_max_of_le_right (le_max_right _ _)
  linarith

end C3c.General
