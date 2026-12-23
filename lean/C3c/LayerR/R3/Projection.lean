module

public import C3c.LayerR.R3.Gram

/-! Conditioning on a joint past is orthogonal projection onto its complement.
The determinant factors exactly for the joint. For a test, projecting out
more than its own past can only reduce the remaining squared length. -/

@[expose] public section

noncomputable section
namespace C3c.LayerR.R3
open C3c.Classes Matrix Submodule
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]


def past (X : ι → E) := span ℂ (Set.range X)

variable [FiniteDimensional ℂ E]

lemma vol_split (X : ι → E) (Y : κ → E) :
    vol (Sum.elim X Y) = vol X * vol (fun j => Y j - (past X).starProjection (Y j)) := by
  let Z := fun j => Y j - (past X).starProjection (Y j)
  have h (j : κ) := (mem_span_range_iff_exists_fun ℂ (v := X)).mp
    ((past X).starProjection_apply_mem (Y j))
  choose c hc using h
  let B : Matrix ι κ ℂ := Matrix.of fun i j => c j i
  have he : Sum.elim X Y = mix (Sum.elim X Z) (fromBlocks 1 B 0 1) := by
    funext j
    cases j with
    | inl i => simp [mix, Fintype.sum_sum_type, Matrix.one_apply]
    | inr j =>
      simp [mix, Fintype.sum_sum_type, Matrix.one_apply, B, hc, Z]
  have hg : gram ℂ (Sum.elim X Z) = fromBlocks (gram ℂ X) 0
      (Matrix.of fun i j => ⟪Z i, X j⟫_ℂ) (gram ℂ Z) := by
    ext i j
    cases i <;> cases j <;> try rfl
    exact (sub_starProjection_mem_orthogonal (K := past X) _) _ (subset_span (Set.mem_range_self _))
  rw [he, vol_mix, det_fromBlocks_zero₂₁, det_one, det_one, one_mul, norm_one, one_pow, mul_one,
    vol, hg, det_fromBlocks_zero₁₂, norm_mul]
  rfl

lemma residual_norm_le {P Q : Submodule ℂ E} (hle : P ≤ Q) (x : E) :
    ‖x - Q.starProjection x‖ ≤ ‖x - P.starProjection x‖ := by
  have hz := Qᗮ.starProjection_apply_eq_zero_iff.mpr
    (show P.starProjection x ∈ Qᗮᗮ by
      rw [orthogonal_orthogonal]
      exact hle (P.starProjection_apply_mem x))
  have h := Qᗮ.norm_starProjection_apply_le (x - P.starProjection x)
  rwa [map_sub, hz, sub_zero, starProjection_orthogonal_val] at h

omit [FiniteDimensional ℂ E] in
lemma vol_unit (X : Unit → E) : vol X = ‖X ()‖^2 := by
  rw [vol, det_unique, gram_apply, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]

lemma vol_last (X : ι → E) (Y : Unit → E) :
    vol (Sum.elim X Y) = vol X * ‖Y () - (past X).starProjection (Y ())‖^2 := by
  rw [vol_split, vol_unit]

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℂ E] in
lemma past_form (S T : ι → E) (x y : ℝ) :
    past (form S T x y) ≤ past (Sum.elim S T) := by
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply add_mem
  · exact Submodule.smul_mem _ _ (subset_span ⟨Sum.inl i, rfl⟩)
  · exact Submodule.smul_mem _ _ (subset_span ⟨Sum.inr i, rfl⟩)

def res (P : Submodule ℂ E) (x : E) := x - P.starProjection x

omit [Fintype ι] [DecidableEq ι] in
lemma res_form (P : Submodule ℂ E) (S T : ι → E) (x y : ℝ) (i : ι) :
    form (res P ∘ S) (res P ∘ T) x y i = res P (form S T x y i) := by
  simp only [res, form, Function.comp_apply, map_add, map_smul, smul_sub]
  abel

lemma vol_test (S T : ι → E) (A B : Unit → E) (x y : ℝ) :
    let P := past (Sum.elim S T)
    vol (form S T x y) * vol (form (res P ∘ A) (res P ∘ B) x y) ≤
      vol (form (Sum.elim S A) (Sum.elim T B) x y) := by
  intro P
  have he : form (Sum.elim S A) (Sum.elim T B) x y =
      Sum.elim (form S T x y) (form A B x y) := by
    funext i
    cases i <;> rfl
  rw [he, vol_last, vol_unit, res_form]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (residual_norm_le (past_form S T x y) _) 2) (norm_nonneg _)

lemma vol_joint (S T : ι → E) (A B : Unit → E) :
    let P := past (Sum.elim S T)
    vol (Sum.elim (Sum.elim S A) (Sum.elim T B)) =
      vol (Sum.elim S T) * vol (Sum.elim (res P ∘ A) (res P ∘ B)) := by
  intro P
  rw [← vol_reindex _ (Equiv.sumSumSumComm ι ι Unit Unit)]
  have he : Sum.elim (Sum.elim S A) (Sum.elim T B) ∘
      Equiv.sumSumSumComm ι ι Unit Unit = Sum.elim (Sum.elim S T) (Sum.elim A B) := by
    funext i
    rcases i with (i|i)|(i|i) <;> rfl
  rw [he, vol_split]
  congr 2
  funext i
  cases i <;> rfl

lemma vol_target (S T : ι → E) (A B : Unit → E)
    (ho : form A B 1 (-2) () ∈ (past (Sum.elim S T))ᗮ) :
    let P := past (Sum.elim S T)
    vol (form (Sum.elim S A) (Sum.elim T B) 1 (-2)) =
      vol (form S T 1 (-2)) * vol (form (res P ∘ A) (res P ∘ B) 1 (-2)) := by
  intro P
  have he : form (Sum.elim S A) (Sum.elim T B) 1 (-2) =
      Sum.elim (form S T 1 (-2)) (form A B 1 (-2)) := by
    funext i
    cases i <;> rfl
  rw [he, vol_last, vol_unit, res_form, res,
    P.starProjection_apply_eq_zero_iff.mpr ho,
    (past (form S T 1 (-2))).starProjection_apply_eq_zero_iff.mpr
      (orthogonal_le (past_form S T 1 (-2)) ho)]

end C3c.LayerR.R3
