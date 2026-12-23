module

public import C3c.LayerR.R3.Schur
public import C3c.LayerR.R3.Scalar

/-! The Schur step followed by conditioning removes one coordinate at a time.
At each step we keep the larger scalar functional, without assuming that a
supremum on the open disk is attained. -/

@[expose] public section

noncomputable section
namespace C3c.LayerR.R3
open C3c.Classes Matrix Submodule
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


lemma gProfile_reindex (S T : ι → E) (e : κ ≃ ι) :
    gProfile (S ∘ e) (T ∘ e) = gProfile S T := by
  have ht (x y : ℝ) : vol (form (S ∘ e) (T ∘ e) x y) = vol (form S T x y) :=
    vol_reindex (form S T x y) e
  have hj : vol (Sum.elim (S ∘ e) (T ∘ e)) = vol (Sum.elim S T) := by
    rw [← vol_reindex _ (Equiv.sumCongr e e)]
    congr 1
    funext i
    cases i <;> rfl
  simp only [gProfile, ht, hj]

variable [FiniteDimensional ℂ E] {w : Weights}

lemma split_bound (hw : w.admissible) (S T : ι → E) (A B : Unit → E)
    (h : LinearIndependent ℂ (Sum.elim (Sum.elim S A) (Sum.elim T B)))
    (ho : form A B 1 (-2) () ∈ (past (Sum.elim S T))ᗮ) :
    LinearIndependent ℂ (Sum.elim S T) ∧
      ∃ u v : ℝ, u^2+v^2 < 1 ∧
        w.L (gProfile (Sum.elim S A) (Sum.elim T B)) ≤
          w.L (gProfile S T) + w.L (gaussian u v) := by
  let P := past (Sum.elim S T)
  let X := res P ∘ A
  let Y := res P ∘ B
  have hj : vol (Sum.elim (Sum.elim S A) (Sum.elim T B)) =
      vol (Sum.elim S T) * vol (Sum.elim X Y) := vol_joint S T A B
  have hp := vol_pos.mpr h
  rw [hj] at hp
  have hs := pos_of_mul_pos_left hp (show 0 ≤ vol (Sum.elim X Y) from norm_nonneg _)
  have hx := pos_of_mul_pos_right hp hs.le
  have h₁ := vol_pos.mp hs
  have h₂ := vol_pos.mp hx
  obtain ⟨u,v,hd,hg⟩ := scalar_reduction hw h₂
  refine ⟨h₁,u,v,hd,le_trans ?_ (add_le_add_right hg _)⟩
  have ht (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
      log₂ (vol (form S T x y))/2 + log₂ (vol (form X Y x y))/2 ≤
      log₂ (vol (form (Sum.elim S A) (Sum.elim T B) x y))/2 := by
    have ha := vol_pos.mpr (form_indep h₁ hxy)
    have hb := vol_pos.mpr (form_indep h₂ hxy)
    rw [← half_mul ha hb]
    exact half_mono (mul_pos ha hb) (vol_test S T A B x y)
  have he : vol (form (Sum.elim S A) (Sum.elim T B) 1 (-2)) =
      vol (form S T 1 (-2)) * vol (form X Y 1 (-2)) := vol_target S T A B ho
  obtain ⟨_,ha,hb,hc,hd',_⟩ := hw
  simp only [Weights.L, gProfile, hj, he, half_mul hs hx,
    half_mul (vol_pos.mpr (form_indep h₁ (x := 1) (y := -2) (by norm_num)))
      (vol_pos.mpr (form_indep h₂ (x := 1) (y := -2) (by norm_num)))]
  linarith only [mul_le_mul_of_nonneg_left (ht 1 0 (by norm_num)) ha,
    mul_le_mul_of_nonneg_left (ht 0 1 (by norm_num)) hb,
    mul_le_mul_of_nonneg_left (ht 1 1 (by norm_num)) hc,
    mul_le_mul_of_nonneg_left (ht 1 (-1) (by norm_num)) hd']

lemma reduce_one (hw : w.admissible) {n : ℕ} (S T : (Fin n ⊕ Unit) → E)
    (h : LinearIndependent ℂ (Sum.elim S T)) :
    ∃ (X Y : Fin n → E), LinearIndependent ℂ (Sum.elim X Y) ∧
      ∃ u v : ℝ, u^2+v^2 < 1 ∧ w.L (gProfile S T) ≤
        w.L (gProfile X Y) + w.L (gaussian u v) := by
  obtain ⟨U,hu,ho⟩ := schur_step h
  have hm : LinearIndependent ℂ (Sum.elim (mix S U) (mix T U)) := by
    rw [← vol_pos, joint_mix]
    exact mul_pos (vol_pos.mpr h) (by positivity)
  have he (F : (Fin n ⊕ Unit) → E) : Sum.elim (F ∘ Sum.inl) (F ∘ Sum.inr) = F := by
    funext i
    cases i <;> rfl
  have hs := split_bound hw (mix S U ∘ Sum.inl) (mix T U ∘ Sum.inl)
    (mix S U ∘ Sum.inr) (mix T U ∘ Sum.inr) (by rw [he, he]; exact hm) ho
  rw [he, he, L_mix hw h hu] at hs
  exact ⟨_,_,hs⟩

theorem gram_reduction (hw : w.admissible) {n : ℕ} (S T : Fin n → E)
    (h : LinearIndependent ℂ (Sum.elim S T)) :
    ∃ u v : ℝ, u^2 + v^2 < 1 ∧ w.L (gProfile S T) ≤ n * w.L (gaussian u v) := by
  induction n with
  | zero =>
    refine ⟨0,0,by norm_num,?_⟩
    simp [gProfile, vol, det_isEmpty, log₂, Weights.L]
  | succ n ih =>
    let e : Fin n ⊕ Unit ≃ Fin (n+1) := Fintype.equivOfCardEq (by simp)
    have hr : LinearIndependent ℂ (Sum.elim (S ∘ e) (T ∘ e)) := by
      have he : Sum.elim (S ∘ e) (T ∘ e) = Sum.elim S T ∘ Equiv.sumCongr e e := by
        funext i
        cases i <;> rfl
      rw [he]
      exact h.comp _ (Equiv.sumCongr e e).injective
    obtain ⟨X,Y,hxy,u,v,hd,hstep⟩ := reduce_one hw _ _ hr
    rw [gProfile_reindex] at hstep
    obtain ⟨a,b,hab,hprev⟩ := ih X Y hxy
    rw [Nat.cast_succ]
    rcases le_total (w.L (gaussian a b)) (w.L (gaussian u v)) with hl|hl
    · refine ⟨u,v,hd,?_⟩
      linarith only [hstep,hprev,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]
    · refine ⟨a,b,hab,?_⟩
      linarith only [hstep,hprev,hl]

end C3c.LayerR.R3
