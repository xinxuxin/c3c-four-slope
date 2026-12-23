module

public import C3c.LayerR.Assembly.Statement

/-! At the full lattice the effective residues are the residue pair of D9.
Reduction modulo q identifies the quotient by Q(Z^m) with the digit group,
and the three classes depend on a pair only up to such an isomorphism. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 Filter Topology
open scoped Classical

section Transport
variable {Ω A B : Type} [Fintype Ω] [AddCommGroup A] [AddCommGroup B]
  {μ : Law Ω} {X Y : Ω → A} (e : A ≃+ B)

lemma profile_equiv : profile μ (e ∘ X) (e ∘ Y) = profile μ X Y := by
  have h (U : Ω → A) : μ.H (fun i => e (U i)) = μ.H U :=
    μ.equiv fun _ _ => e.injective.eq_iff
  unfold profile
  congr 1
  · exact h X
  · exact h Y
  · rw [← h]; congr 1; funext i; simp
  · rw [← h]; congr 1; funext i; simp
  · rw [← h]; congr 1; funext i; simp
  · exact μ.equiv fun i j => by simp

lemma bin_push {η : ℝ} {m : ℕ} (h : Bin μ X Y η m) : Bin μ (e ∘ X) (e ∘ Y) η m := by
  obtain ⟨n,φ,hs,ht⟩ := h
  refine ⟨n, φ.comp e.symm.toAddMonoidHom, ?_⟩
  have hw (i) : (φ.comp e.symm.toAddMonoidHom) ((e ∘ X) i - (e ∘ Y) i) = φ (X i - Y i) := by
    simp
  simp only [hw]
  unfold Law.cond at hs ht ⊢
  constructor
  · refine le_of_eq_of_le (congrArg₂ (· - ·) (μ.equiv fun i j => ?_)
      (μ.equiv fun i j => ?_)) hs <;> simp
  · refine le_of_eq_of_le (congrArg₂ (· - ·) (μ.equiv fun i j => ?_)
      (μ.equiv fun i j => ?_)) ht <;> simp

lemma block_push {k : ℝ} (h : Block μ X Y k) : Block μ (e ∘ X) (e ∘ Y) k := by
  rcases h with ⟨n,φ,hn,h⟩ | h
  · refine .inl ⟨n, φ.comp e.symm.toAddMonoidHom, hn, le_of_eq_of_le ?_ h⟩
    unfold Law.cond
    refine congrArg₂ (· - ·) (μ.equiv fun i j => ?_) (μ.equiv fun i j => ?_) <;> simp
  · exact .inr (by rwa [profile_equiv])

lemma blocks_push {k : ℝ} (h : Blocks μ X Y k) : Blocks μ (e ∘ X) (e ∘ Y) k := by
  cases h with
  | leaf hk h => exact .leaf hk (block_push e h)
  | split f hi left right =>
    refine .split (e.symm.trans f) ?_ ?_ ?_
    · simpa using hi
    · simpa using left
    · simpa using right

/-- All class conditions are invariant under an isomorphism of the residue group. -/
lemma classes_equiv :
    (∀ (η : ℝ) (m : ℕ), Bin μ (e ∘ X) (e ∘ Y) η m ↔ Bin μ X Y η m) ∧
    (∀ (K : ℝ) (m : ℕ), Exc μ (e ∘ X) (e ∘ Y) K m ↔ Exc μ X Y K m) ∧
    (∀ k : ℝ, Blocks μ (e ∘ X) (e ∘ Y) k ↔ Blocks μ X Y k) := by
  have hx : e.symm ∘ (e ∘ X) = X := by funext i; simp
  have hy : e.symm ∘ (e ∘ Y) = Y := by funext i; simp
  refine ⟨fun η m => ⟨fun h => ?_, bin_push e⟩, fun K m => ?_,
    fun k => ⟨fun h => ?_, blocks_push e⟩⟩
  · simpa only [hx,hy] using bin_push e.symm h
  · unfold Exc; rw [profile_equiv]
  · simpa only [hx,hy] using blocks_push e.symm h

end Transport

section Top
variable {m : ℕ} (q : Fin m → ℕ) [∀ j, NeZero (q j)]

omit [∀ j, NeZero (q j)] in
lemma effective_top : (effective (⊤ : AddSubgroup (Pair m))).map (diagonal q) =
    (reduce q).ker := by
  have h : effective (⊤ : AddSubgroup (Pair m)) = ⊤ := by
    refine top_unique (le_trans ?_ le_sup_left)
    intro x _
    exact ⟨(x,0), AddSubgroup.mem_top _, rfl⟩
  rw [h, ← AddMonoidHom.range_eq_map, diagonal_range]

/-- The quotient defining the effective residues is the digit group. -/
def topEquiv : (Vec m ⧸ (effective (⊤ : AddSubgroup (Pair m))).map (diagonal q)) ≃+ Digits q :=
  (QuotientAddGroup.quotientAddEquivOfEq (effective_top q)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (reduce q)
      fun x => ⟨digits q x, reduce_digits q x⟩)

lemma top_residue {Ω : Type} (X : Ω → Digits q) :
    topEquiv q ∘ residue (effective (⊤ : AddSubgroup (Pair m))) (diagonal q) (digits q ∘ X) =
      X := by
  funext i
  exact reduce_digits q (X i)

/-- The hypotheses of `R2.class_rates` at Λ = ⊤ are those of D9. -/
theorem top_residue_classes {Ω : Type} [Fintype Ω] (μ : Law Ω) (X Y : Ω → Digits q) :
    let A := residue (effective (⊤ : AddSubgroup (Pair m))) (diagonal q) (digits q ∘ X)
    let B := residue (effective (⊤ : AddSubgroup (Pair m))) (diagonal q) (digits q ∘ Y)
    (∀ (η : ℝ) (n : ℕ), Bin μ A B η n ↔ Bin μ X Y η n) ∧
    (∀ (K : ℝ) (n : ℕ), Exc μ A B K n ↔ Exc μ X Y K n) ∧
    (∀ k : ℝ, Blocks μ A B k ↔ Blocks μ X Y k) ∧
    (∀ n : ℕ, ProdClass μ A B n ↔ ProdClass μ X Y n) := by
  intro A B
  have h := classes_equiv (μ := μ) (X := A) (Y := B) (topEquiv q)
  rw [show topEquiv q ∘ A = X from top_residue q X,
    show topEquiv q ∘ B = Y from top_residue q Y] at h
  exact ⟨fun η n => (h.1 η n).symm, fun K n => (h.2.1 K n).symm, fun k => (h.2.2 k).symm,
    fun n => exists_congr fun k => and_congr_right fun _ => (h.2.2 k).symm⟩

end Top

/-- For the full lattice Λ = ⊤, the class conditions on effective residues
are exactly the D9 conditions on the residue pair (X,Y) in ∏ ZMod (q j).
The allocation a in the product class is preserved, so `Blocks` may be
used directly in `ProductFamily.broad`. -/
theorem top_classes (b : Lift) (h : b.L = ⊤) :
    (b.binaryClass ↔ Bin b.μ b.X b.Y (1/50000) b.m) ∧
    (b.excessClass ↔ Exc b.μ b.X b.Y 2 b.m) ∧
    (∀ a : ℝ, Blocks b.μ b.left b.right a ↔ Blocks b.μ b.X b.Y a) ∧
    (ProdClass b.μ b.left b.right b.m ↔ ProdClass b.μ b.X b.Y b.m) := by
  unfold Lift.binaryClass Lift.excessClass Lift.left Lift.right
  rw [h]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := top_residue_classes b.q b.μ b.X b.Y
  exact ⟨h₁ _ _, h₂ _ _, h₃, h₄ _⟩

/-- A D9 product class at Λ = ⊤ gives an admissible product family. -/
theorem ProductFamily.of_top (b : Lift) (h : b.L = ⊤)
    (hc : ProdClass b.μ b.X b.Y b.m) : ∃ a ≤ 0, ProductFamily b.tables a := by
  obtain ⟨k,hk,hb⟩ := hc
  exact ⟨k-b.m, sub_nonpos.mpr hk, .broad b (((top_classes b h).2.2.1 k).mpr hb)⟩

/-- `binary_rate` with the hypothesis of D9. -/
theorem binary_rate_top (b : ℕ → Lift) (hL : ∀ i, (b i).L = ⊤)
    (h : ∀ i, Bin (b i).μ (b i).X (b i).Y (1/50000) (b i).m)
    (x : ℕ → ℝ) (hx : ∀ i, BroadRate (b i).tables (x i))
    {r : ℝ} (hr : Tendsto x atTop (𝓝 r)) : r ≤ 1.702978620110 :=
  binary_rate b (fun i => (top_classes _ (hL i)).1.mpr (h i)) x hx hr

/-- `product_rate` for a single broad lift per block, with the hypothesis of D9. -/
theorem product_rate_top (b : ℕ → Lift) (hL : ∀ i, (b i).L = ⊤)
    (h : ∀ i, ProdClass (b i).μ (b i).X (b i).Y (b i).m)
    (x : ℕ → ℝ) (hx : ∀ i, BroadRate (b i).tables (x i))
    {r : ℝ} (hr : Tendsto x atTop (𝓝 r)) : r ≤ 1.727607151844 :=
  product_rate (fun i => (b i).tables) (fun i => ProductFamily.of_top _ (hL i) (h i)) x hx hr

/-- `excess_rate` with the hypothesis of D9. -/
theorem excess_rate_top (b : ℕ → Lift) (hL : ∀ i, (b i).L = ⊤)
    (h : ∀ i, Exc (b i).μ (b i).X (b i).Y 2 (b i).m)
    (x : ℕ → ℝ) (hx : ∀ i, BroadRate (b i).tables (x i))
    {r : ℝ} (hr : Tendsto x atTop (𝓝 r)) : r ≤ 1.734435464403 :=
  excess_rate b (fun i => (top_classes _ (hL i)).2.1.mpr (h i)) x hx hr

end C3c.LayerR.Assembly
