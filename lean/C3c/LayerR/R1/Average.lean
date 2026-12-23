module

public import C3c.LayerR.R1.Types

@[expose] public section
noncomputable section
namespace C3c.LayerR.R1.Batch
open Classes Cond292.Hash Finset Real Filter Topology
open scoped Classical

variable {Ω : Type} [Fintype Ω] {p : ℕ} [Fact p.Prime]
  {s : Source Ω p} (B : Batch s)

lemma Q_pos : 0 < B.Q := by unfold Q; positivity

lemma scale_pos (u : ℝ) : 0 < B.scale u := by
  have := B.Q_pos
  unfold scale
  positivity

omit [Fact p.Prime] in
lemma read_test (r : Fin 4) :
    tests (B.read s.S) (B.read s.T) r = B.read (![s.S,s.T,s.S+s.T,s.S-s.T] r) := by
  fin_cases r <;> rfl

omit [Fact p.Prime] in
lemma separated (f : Ω → ℤ)
    (hf : f ∈ ([s.S,s.T,s.S+s.T,s.S-s.T,s.S-2 • s.T] : List (Ω → ℤ))) :
    separates p (univ.image (B.read f)) := by
  intro x hx y hy h
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  obtain ⟨w,_,rfl⟩ := mem_image.mp hy
  by_contra! he
  exact h (funext fun i => s.sep f hf (w.val i) (v.val i) (he i))

lemma edge_sparse : sparse (flat B.Hashes) B.label univ B.Q⁻¹ := by
  apply sparse_tags
  · intro i j he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    apply Subtype.ext
    funext l
    exact s.joint (Prod.ext (congrFun h₁ l) (congrFun h₂ l))
  · intro r
    rw [B.read_test]
    apply B.separated
    fin_cases r <;> simp

lemma target_sparse : sparse (flat B.Hashes) linear (univ.image B.D) B.Q⁻¹ := by
  intro i hi j hj hne
  have hs : separates p (univ.image B.D) := B.separated _ (by simp)
  have h := collision (a := B.rows) (hs i hi j hj hne)
  refine le_trans (le_of_eq ?_) h.le
  apply congrArg (flat B.Hashes).E
  funext l
  by_cases e : linear l j = linear l i <;> simp [e]

lemma target_compatible (h : B.Hashes) (i j : B.Edge) (he : B.label h i = B.label h j) :
    linear h (B.D i) = linear h (B.D j) := by
  obtain ⟨hs,ht⟩ := Prod.mk.inj he
  ext k
  simpa [D, read, linear, two_smul, sub_mul, add_mul, sum_add_distrib, sum_sub_distrib]
    using congrArg₂ (fun a b => a - (b+b)) (congrFun hs k) (congrFun ht k)

/-- The distinguished item contributes one even when there are no
other candidates. This also handles zero hash rows. -/
lemma bucket {I A : Type} (f : B.Hashes → I → A) (t : Finset I) (i : I)
    (hi : i ∈ t) (hs : sparse (flat B.Hashes) f t B.Q⁻¹)
    (u : ℝ) (ht : (t.card : ℝ) ≤ exp (B.n * u * log 2))
    (g : B.Hashes → ℝ)
    (hg : ∀ h, g h ≤ ((t.filter fun j => f h j = f h i).card : ℝ)) :
    (flat B.Hashes).E (fun h => g h / B.scale u) ≤ 1 := by
  have hq := B.Q_pos
  have he : (flat B.Hashes).E g ≤ B.scale u := by
    have hm : ∀ h, g h ≤ 1 + (others t (f h) i).card := by
      intro h
      refine (hg h).trans ?_
      have hsub : (t.filter fun j => f h j = f h i) ⊆ insert i (others t (f h) i) := by
        intro j hj
        by_cases e : j = i
        · simp [e]
        · exact mem_insert_of_mem (mem_filter.mpr
            ⟨(mem_filter.mp hj).1, e, (mem_filter.mp hj).2⟩)
      rw [add_comm]
      exact_mod_cast (card_le_card hsub).trans (card_insert_le ..)
    refine ((flat B.Hashes).E_mono hm).trans ?_
    rw [Cond292.Law.E_add, Cond292.Law.E_const]
    exact add_le_add le_rfl ((others_bound _ f t _ (by positivity) hs i hi).trans
      (mul_le_mul_of_nonneg_right ht (by positivity)))
  simp only [div_eq_mul_inv, Cond292.Law.E, ← mul_assoc, ← sum_mul]
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ (B.scale_pos u)).mpr (by rw [one_mul]; exact he)

lemma expected_load (i : B.Edge) : (flat B.Hashes).E (fun h => B.load h i) ≤ 2 := by
  unfold load
  rw [Cond292.Law.E_add]
  rw [show (2:ℝ) = 1+1 by norm_num]
  apply add_le_add
  · apply B.bucket linear (univ.image B.D) (B.D i) (mem_image_of_mem _ (mem_univ i))
      B.target_sparse _ (B.projection _)
    intro h
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    simp only [slice, fiber, mem_filter] at hj
    simp only [mem_filter]
    exact ⟨mem_image_of_mem _ (mem_univ j), B.target_compatible h j i hj.2⟩
  · have hm : ((fiber B.X i).card : ℝ) ≤ exp (B.n * (s.P.J - s.P.M) * log 2) := by
      unfold X
      rw [B.read_test, show s.P.M = _ from s.maximal.symm]
      exact B.completions _ _
    apply B.bucket B.label (fiber B.X i) i (by simp [fiber])
      (B.edge_sparse.mono (subset_univ _)) _ hm
    intro h
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    simp only [slice, fiber, mem_filter] at hj ⊢
    exact ⟨⟨hj.1.1, hj.2⟩, hj.1.2⟩

/-- Averaging over the original edge cancels the size in each occupied
cell. Empty cells contribute zero and cost at most the same allowance. -/
lemma group_score {I L : Type} [Fintype I] [Fintype L] [DecidableEq L]
    (tag : I → L) (g : I → ℝ) (a : ℝ) (ha : 0 ≤ a) :
    (∑ i, (a + ∑ j ∈ fiber tag i, g j) / (fiber tag i).card) ≤
      Fintype.card L * a + ∑ i, g i := by
  rw [← sum_fiberwise univ tag, ← sum_fiberwise univ tag g, ← card_univ,
    ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum
  intro l _
  let t := univ.filter fun i => tag i = l
  have hs (i) (hi : i ∈ t) : fiber tag i = t := by
    unfold fiber
    rw [(mem_filter.mp hi).2]
    congr 1
  calc
    _ = ∑ _ ∈ t, (a + ∑ j ∈ t, g j) / t.card :=
      sum_congr rfl fun i hi => by rw [hs i hi]
    _ ≤ a + ∑ j ∈ t, g j := by
      by_cases he : t = ∅
      · simpa [he] using ha
      rw [sum_const, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ (by exact_mod_cast card_ne_zero.mpr (ne_empty_iff_nonempty.mp he))]

lemma total_score :
    (flat B.Hashes).E (fun h => ∑ i, B.score (h,i)) ≤ 3 * Fintype.card B.Edge := by
  have h (l : B.Hashes) :
      ∑ i, B.score (l,i) ≤ (Fintype.card B.Edge:ℝ) + ∑ i, B.load l i := by
    have he := group_score (B.label l) (B.load l) (Fintype.card B.Edge / B.Q^2) (by positivity)
    rw [Fintype.card_prod, Nat.cast_mul, ← sq, show (Fintype.card (Tag p B.rows) : ℝ) = B.Q
      from rfl, mul_comm (B.Q^2), div_mul_cancel₀ _ (pow_ne_zero 2 B.Q_pos.ne')] at he
    exact he
  refine ((flat B.Hashes).E_mono h).trans ?_
  rw [Cond292.Law.E_add, Cond292.Law.E_const,
    Cond292.Law.E_sum _ univ (fun i l => B.load l i)]
  have hsum := sum_le_sum (s := univ) (fun i _ => B.expected_load i)
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  linarith

end C3c.LayerR.R1.Batch
