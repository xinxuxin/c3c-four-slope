module

public import C3c.General.Pinsker
public import C3c.General.Tangent

@[expose] public section
noncomputable section
namespace C3c.General
open Finset Real Cond292.Law
open scoped Classical

variable {Ω A : Type} [Fintype Ω] (μ : Cond292.Law Ω) (R : Ω → Bool)

lemma false_mass : μ.mass R false = 1 - μ.mass R true := by
  have h := total_mass μ R univ (fun _ => mem_univ _)
  rw [Fintype.sum_bool] at h
  linarith

lemma bool_entropy : μ.H R = binEntropy (μ.mass R true) := by
  have h := sum_mass_real μ R univ (fun _ => mem_univ _) (fun b => -log (μ.mass R b))
  rw [Fintype.sum_bool,false_mass] at h
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def,Cond292.Law.H,← h]
  ring

abbrev Tail (R : Ω → Bool) := {i // R i = true}

lemma tail_sum (u : Ω → ℝ) :
    ∑ i : Tail R, u i.val = ∑ i ∈ univ.filter (fun i => R i = true), u i :=
  (sum_subtype (p := fun i => R i = true) (F := inferInstanceAs (Fintype (Tail R))) (univ.filter fun i => R i = true) (by simp) u).symm

variable (hp : 0 < μ.mass R true)

def tailLaw : Cond292.Law (Tail R) where
  w i := μ.w i.val / μ.mass R true
  pos i := div_pos (μ.pos _) hp
  total := by
    rw [tail_sum R (fun i => μ.w i / μ.mass R true)]
    simp only [div_eq_mul_inv,← sum_mul]
    have hh := μ.mass_E R true
    simp only [E,mul_ite,mul_one,mul_zero,← sum_filter] at hh
    rw [← hh,mul_inv_cancel₀ hp.ne']

lemma split_E (f : Ω → ℝ) (a : ℝ) (hf : ∀ i, R i = false → f i = a) :
    μ.E f = μ.mass R true * (tailLaw μ R hp).E (fun i => f i.val) + μ.mass R false * a := by
  unfold E
  rw [← sum_filter_add_sum_filter_not univ (fun i => R i = true)]
  congr 1
  · unfold tailLaw
    dsimp only
    rw [tail_sum R (fun i => μ.w i / μ.mass R true * f i), mul_sum]
    exact sum_congr rfl fun i _ => by field_simp
  · rw [μ.mass_E R false]
    simp only [Bool.not_eq_true,E,mul_ite,mul_one,mul_zero,← sum_filter,sum_mul]
    exact sum_congr rfl fun i hi => by rw [hf i (mem_filter.mp hi).2]

lemma split_mass (Y : Ω → A) (y : A) :
    μ.mass (fun i => (R i,Y i)) (true,y) =
      μ.mass R true * (tailLaw μ R hp).mass (fun i => Y i.val) y := by
  rw [μ.mass_E,(tailLaw μ R hp).mass_E,
    split_E μ R hp _ 0 (by intro i hi; simp [hi])]
  rw [mul_zero,add_zero]
  congr 2
  funext i
  simp [i.property]

/-- Entropy chain rule when the false branch is constant. -/
lemma split_H (Y : Ω → A) (y : A) (hy : ∀ i, R i = false → Y i = y) :
    μ.H (fun i => (R i,Y i)) =
      binEntropy (μ.mass R true) + μ.mass R true * (tailLaw μ R hp).H (fun i => Y i.val) := by
  let F i := (R i,Y i)
  let ν := tailLaw μ R hp
  let V : Tail R → A := fun i => Y i.val
  have hf : μ.mass F (false,y) = μ.mass R false := by
    rw [μ.mass_E,μ.mass_E]
    congr 1
    funext i
    cases h : R i <;> simp [F,h,hy]
  have ht (i : Tail R) : -log (μ.mass F (F i.val)) =
      -log (μ.mass R true) + -log (ν.mass V (V i)) := by
    have he : μ.mass F (F i.val) = μ.mass R true * ν.mass V (V i) := by
      change μ.mass F (R i.val,Y i.val) = _
      rw [i.property]
      exact split_mass μ R hp Y _
    rw [he,log_mul hp.ne' (ν.mass_pos V i).ne']
    ring
  change μ.E (fun i => -log (μ.mass F (F i))) = _ + _ * ν.H V
  rw [split_E μ R hp _ (-log (μ.mass R false)) (by
    intro i hi
    rw [show F i = (false,y) from Prod.ext hi (hy i hi),hf])]
  simp_rw [ht]
  rw [E_add,E_const,false_mass,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  change _ = _ + _ * ν.E (fun i => -log (ν.mass V (V i)))
  ring

def changed (Y : Ω → A) (y : A) (i : Ω) := decide (Y i ≠ y)

def changeProb (ν : Cond292.Law Ω) (Y : Ω → A) (y : A) :=
  ν.mass (changed Y y) true

lemma changeProb_mem (Y : Ω → A) (y : A) : changeProb μ Y y ∈ Set.Icc (0:ℝ) 1 := by
  unfold changeProb
  refine ⟨mass_nonneg μ _ _,?_⟩
  have h := mass_nonneg μ (changed Y y) false
  rw [false_mass] at h
  linarith

lemma changeProb_E (Y : Ω → ℤ) (y : ℤ) :
    changeProb μ Y y = μ.E (fun i => if Y i = y then 0 else 1) := by
  rw [changeProb, μ.mass_E]
  simp [changed]

/-- G9. Data processing for the bit indicating a changed test. -/
lemma test_split (Y : Ω → A) (y : A) (hy : ∀ i, R i = false → Y i = y) :
    let ν := tailLaw μ R hp
    let V : Tail R → A := fun i => Y i.val
    μ.mass R true * ν.H V + gain (μ.mass R true) (changeProb ν V y) ≤ μ.H Y := by
  let ν := tailLaw μ R hp
  let V : Tail R → A := fun i => Y i.val
  let B := changed Y y
  have hb i (hi : R i = false) : B i = false := by simp [B,changed,hy i hi]
  have he : μ.mass B true = μ.mass R true * changeProb ν V y := by
    rw [μ.mass_E,split_E μ R hp _ 0 (by intro i hi; simp [hb i hi]),changeProb,ν.mass_E]
    rw [mul_zero,add_zero]
    rfl
  have h := μ.cond_le R Y B (fun i j e => by simp [B,changed,e])
  unfold Cond292.Law.cond at h
  rw [split_H μ R hp Y y hy,split_H μ R hp B false hb,bool_entropy μ B,he,
    bool_entropy (tailLaw μ R hp) (fun i => B i.val)] at h
  change binEntropy _ + μ.mass R true * ν.H V - μ.H Y ≤
    binEntropy _ + μ.mass R true * binEntropy (changeProb ν V y) -
    binEntropy (μ.mass R true * changeProb ν V y) at h
  dsimp only [gain]
  linarith

end C3c.General
