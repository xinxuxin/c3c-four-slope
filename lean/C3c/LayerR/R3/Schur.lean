module

public import C3c.LayerR.R3.Projection
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! One step of complex Schur triangularization. The Gram matrix of D is the
metric, so there is no need to construct a whitening square root. An eigenvector
of the adjoint regression supplies the last direction. The earlier directions
are a basis of its orthogonal hyperplane in that metric. -/

@[expose] public section

noncomputable section
namespace C3c.LayerR.R3
open C3c.Classes Matrix Submodule
open scoped InnerProductSpace ComplexOrder ComplexConjugate

variable {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Module

omit [DecidableEq ι] in
lemma cross_inner (T D : ι → E) (x v : ι → ℂ) :
    ⟪Fintype.linearCombination ℂ T x, Fintype.linearCombination ℂ D v⟫_ℂ =
      star x ⬝ᵥ (Matrix.of fun i j => ⟪T i, D j⟫_ℂ) *ᵥ v := by
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, sum_inner]
  simp only [dotProduct, mulVec, Pi.star_apply, of_apply, Complex.star_def, inner_smul_left,
    inner_sum, inner_smul_right, mul_comm]
  simp only [Finset.sum_mul, mul_assoc]

lemma regression_eigenvector [Nonempty ι] (T D : ι → E) (hd : LinearIndependent ℂ D) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ x : ι → ℂ,
      ⟪Fintype.linearCombination ℂ D x, Fintype.linearCombination ℂ D v⟫_ℂ = 0 →
      ⟪Fintype.linearCombination ℂ T x, Fintype.linearCombination ℂ D v⟫_ℂ = 0 := by
  let G := gram ℂ D
  let B := Matrix.of fun i j => ⟪T i, D j⟫_ℂ
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue (G⁻¹ * B).mulVecLin
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr
    (det_gram_ne_zero_iff_linearIndependent.mpr hd)
  have he : B *ᵥ v = z • G *ᵥ v := by
    have he := congrArg G.mulVec hv.apply_eq_smul
    rwa [mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv G hu,
      Matrix.one_mul, mulVec_smul] at he
  refine ⟨v,hv.2,fun x hx => ?_⟩
  rw [cross_inner] at hx ⊢
  change star x ⬝ᵥ G *ᵥ v = 0 at hx
  change star x ⬝ᵥ B *ᵥ v = 0
  rw [he, dotProduct_smul, hx, smul_zero]

variable {n : ℕ}

lemma hyperplane_basis {f : Dual ℂ ((Fin n ⊕ Unit) → ℂ)} {v : (Fin n ⊕ Unit) → ℂ}
    (hv : f v ≠ 0) :
    ∃ U : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ, U.det ≠ 0 ∧
      U.col (.inr ()) = v ∧ ∀ i, f (U.col (.inl i)) = 0 := by
  have hf : f ≠ 0 := fun he => hv (by rw [he]; rfl)
  have hn : finrank ℂ (LinearMap.ker f) = n := by
    apply Nat.add_right_cancel (m := 1)
    simpa using Dual.finrank_ker_add_one_of_ne_zero hf
  let b := finBasisOfFinrankEq ℂ (LinearMap.ker f) hn
  let u := Sum.elim (fun i => (b i).val) (fun _ : Unit => v)
  let U := Matrix.of fun i j => u j i
  refine ⟨U, ?_, rfl, fun i => (b i).property⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
    mulVec_injective_iff]
  change LinearIndependent ℂ u
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  simp only [Fintype.sum_sum_type, u, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique] at hg
  have hz : g (.inr ()) = 0 := by
    have he := congrArg f hg
    have hb (i) : f (b i).val = 0 := (b i).property
    simpa [map_sum, hb, hv] using he
  have he : ∑ i, g (.inl i) • b i = 0 := by
    apply Subtype.ext
    simpa [hz] using hg
  rintro (i|i)
  · exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => g (.inl j)) he i
  · exact hz

lemma schur_step {S T : (Fin n ⊕ Unit) → E} (h : LinearIndependent ℂ (Sum.elim S T)) :
    ∃ U : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ, U.det ≠ 0 ∧
      form (mix S U) (mix T U) 1 (-2) (.inr ()) ∈
        (past (Sum.elim (mix S U ∘ Sum.inl) (mix T U ∘ Sum.inl)))ᗮ := by
  let D := form S T 1 (-2)
  have hd : LinearIndependent ℂ D := form_indep h (by norm_num)
  obtain ⟨v,hv,hr⟩ := regression_eigenvector T D hd
  let d := Fintype.linearCombination ℂ D v
  have hne : d ≠ 0 := fun he =>
    hv (hd.fintypeLinearCombination_injective (he.trans (map_zero _).symm))
  let f := (innerₛₗ ℂ d).comp (Fintype.linearCombination ℂ D)
  have hf : f v ≠ 0 := by
    change ⟪d, d⟫_ℂ ≠ 0
    simpa using hne
  obtain ⟨U,hu,hv',hu'⟩ := hyperplane_basis hf
  refine ⟨U,hu,?_⟩
  have hm (i) : ⟪mix D U (.inl i), d⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (hu' i)
  have ht (i) : ⟪mix T U (.inl i), d⟫_ℂ = 0 := hr _ (hm i)
  have hs (i) : ⟪mix S U (.inl i), d⟫_ℂ = 0 := by
    have he := hm i
    unfold D at he
    rw [← form_mix] at he
    simpa [form, inner_add_left, inner_smul_left, ht] using he
  rw [form_mix]
  change Fintype.linearCombination ℂ D (U.col (.inr ())) ∈ _
  rw [hv']
  intro x hx
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun ℂ).mp hx
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [inner_smul_left]
  cases i with
  | inl i => exact mul_eq_zero_of_right _ (hs i)
  | inr i => exact mul_eq_zero_of_right _ (ht i)

end C3c.LayerR.R3
