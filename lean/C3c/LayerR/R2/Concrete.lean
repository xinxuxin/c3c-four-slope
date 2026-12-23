module

public import C3c.LayerR.R2.Statement
public import C3c.LayerR.R2.Digits
public import C3c.LayerR.R2.Rates

/-! # Lattice entropy corrections in the broad lift

* `grid_limit` subtracts the unrestricted-grid profile at the same cutoff
  and mesh. This isolates the arithmetic contribution without computing
  any differential entropies.
* `lattice_lift` specializes to canonical digits and compares all three
  functionals with the effective residue profile.
* `broad_limit` takes type limits before passing to the mesh and cutoff
  limits. The required analytic inputs are independent of the lattice.
* `class_rates` applies the three scalar Gaussian bounds at that limit.
-/

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology Real
open scoped Classical

variable {X Y W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]


variable {m : ℕ}

def entries (p : Sample (G × G)) :=
  profile p.law (fun i => (p.val i).1) (fun i => (p.val i).2)

/-- The concrete independent lift with diagonal multiplication Q. -/
def lifted (p : Sample (G × G)) (Q : G →+ V) (μ : Law Ω) (R T : Ω → V) :=
  mix μ p fun i x => (R i, T i) + Q.prodMap Q x

lemma row_lift (a : Row) (p : Sample (G × G)) (Q : G →+ V) (μ : Law Ω) (R T : Ω → V) :
    (lifted p Q μ R T).map a.form =
      mix μ p (fun i x => a.form (R i,T i) + Q (a.form x)) := by
  have commute (x : G × G) : a.form (Q.prodMap Q x) = Q (a.form x) := by
    cases a
    · rfl
    · rfl
    · exact (map_add Q x.1 x.2).symm
    · exact (map_sub Q x.1 x.2).symm
    · change Q x.1 - 2 • Q x.2 = Q (x.1 - 2 • x.2)
      rw [map_sub, map_nsmul]
  simp only [lifted, Sample.map, mix, Function.comp_def, map_add, commute]
  rfl

variable (g : Cutoff m) (Λ : AddSubgroup (Pair m)) (hΛ : 0 < Λ.index)
  (Q : Vec m →+ V) (hQ : Function.Injective Q) (μ : Law Ω) (R T : Ω → V)

include hΛ hQ in
lemma row_limit (a : Row) :
    Tendsto (fun k => ((lifted (g.grid Λ k) Q μ R T).map a.form).H -
      ((g.grid ⊤ k).map a.form).H) atTop
      (𝓝 (μ.H (residue (Λ.map a.form) Q (fun i => a.form (R i,T i))) -
        Lattice.bits (Λ.map a.form))) := by
  simp_rw [row_lift]
  exact coset_limit Λ hΛ _ a.onto Q hQ μ _ (g.mesh Λ)
    (Eventually.of_forall fun k => pow_pos (K_pos k) _) (a.boxes g)

include hΛ hQ in
lemma joint_limit (hR : ∀ i j, R i - R j ∈ Q.range → R i = R j)
    (hT : ∀ i j, T i - T j ∈ Q.range → T i = T j) :
    Tendsto (fun k => (lifted (g.grid Λ k) Q μ R T).H - (g.grid ⊤ k).H) atTop
      (𝓝 (μ.H (fun i => (R i,T i)) - Lattice.bits Λ)) := by
  have hinj : Function.Injective (Q.prodMap Q) := fun _ _ he =>
    Prod.ext (hQ (congrArg Prod.fst he)) (hQ (congrArg Prod.snd he))
  have h := coset_limit Λ hΛ (AddMonoidHom.id _) Function.surjective_id
    (Q.prodMap Q) hinj μ (fun i => (R i, T i)) (g.mesh Λ)
    (Eventually.of_forall fun k => pow_pos (K_pos k) _) g.joint_boxes
  have hj : μ.H (residue (Λ.map (AddMonoidHom.id _)) (Q.prodMap Q) (fun i => (R i,T i))) =
      μ.H (fun i => (R i,T i)) := by
    apply μ.equiv
    intro i j
    apply canonical
    rintro a b ⟨x,hx⟩
    exact Prod.ext (hR a b ⟨x.1,congrArg Prod.fst hx⟩) (hT a b ⟨x.2,congrArg Prod.snd hx⟩)
  rw [hj, AddSubgroup.map_id] at h
  exact h

include hΛ hQ in
/-- All six entropy differences at a fixed cutoff. The Gaussian and common
mesh terms belong to the full-grid profile on the right of the difference. -/
theorem grid_limit (hR : ∀ i j, R i - R j ∈ Q.range → R i = R j)
    (hT : ∀ i j, T i - T j ∈ Q.range → T i = T j) :
    Differences (fun k => entries (lifted (g.grid Λ k) Q μ R T))
      (fun k => entries (g.grid ⊤ k)) (correction Λ Q μ R T) := by
  have h := row_limit g Λ hΛ Q hQ μ R T
  exact ⟨h .s, h .t, h .plus, h .minus, h .target, joint_limit g Λ hΛ Q hQ μ R T hR hT⟩

/-- D7 with q = 1 allowed. At a fixed cutoff the actual lift has precisely
the six corrections in E. The residue hypotheses are tested on P. -/
theorem lattice_lift (f : Cutoff m) (L : AddSubgroup (Pair m)) (hL : 0 < L.index)
    (q : Fin m → ℕ) [∀ j, NeZero (q j)] (ν : Law Ω) (X Y : Ω → Digits q) :
    let A := digits q ∘ X
    let B := digits q ∘ Y
    let D := diagonal q
    let E := correction L D ν A B
    let P := profile ν (residue (effective L) D A) (residue (effective L) D B)
    Differences (fun k => entries (lifted (f.grid L k) D ν A B))
      (fun k => entries (f.grid ⊤ k)) E ∧
    binary.L E ≤ binary.L P ∧ product.L E ≤ product.L P ∧ excess.L E ≤ excess.L P :=
  ⟨grid_limit f L hL _ (diagonal_inj q) ν _ _ (digits_canonical q X) (digits_canonical q Y),
    three_bounds L hL _ (diagonal_inj q) ν _ _ (digits_canonical q X) (digits_canonical q Y)⟩

/-- After the ordinary Gaussian limit, K11 uses the corrected profile.
For target-based hypotheses it is essential to test the effective residues. -/
theorem class_rates (L : AddSubgroup (Pair m)) (hL : 0 < L.index)
    (q : Fin m → ℕ) [∀ j, NeZero (q j)] (ν : Law Ω) (X Y : Ω → Digits q)
    {u v b : ℝ} (hm : 1 ≤ m) (hd : u^2 + v^2 < 1)
    (hr : LimitingRate (lift (correction L (diagonal q) ν (digits q ∘ X) (digits q ∘ Y))
      m u v) b) :
    let A := residue (effective L) (diagonal q) (digits q ∘ X)
    let B := residue (effective L) (diagonal q) (digits q ∘ Y)
    (Bin ν A B (1/50000) m → b ≤ 1.702978620110) ∧
    (ProdClass ν A B m → b ≤ 1.727607151844) ∧
    (Exc ν A B 2 m → b ≤ 1.734435464403) := by
  intro A B
  let : Finite (Vec m ⧸ (effective L).map (diagonal q)) := effective_finite q L hL
  let := Fintype.ofFinite (Vec m ⧸ (effective L).map (diagonal q))
  obtain ⟨h₁,h₂,h₃⟩ := three_bounds L hL _ (diagonal_inj q) ν _ _
    (digits_canonical q X) (digits_canonical q Y)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (LimitingRate.lift binary_weights.1 hm (h₁.trans (binary_residue ν A B h))
      (binary_gaussian hd) hr).trans binary_weights.2.le
  · exact (LimitingRate.lift product_weights.1 hm (h₂.trans (product_residue ν A B h))
      (product_gaussian hd) hr).trans product_weights.2.le
  · exact (LimitingRate.lift excess_weights.1 hm (h₃.trans (excess_residue ν A B h))
      (excess_gaussian hd) hr).trans_eq excess_weights.2

/-- D8 for the concrete grid, allowing a sequence of compact cutoffs.
The two analytic inputs concern only the unrestricted mesh. At each fixed
cutoff n, hfull centres its ordinary-grid entropies. Then hcut passes from
the cutoff profiles to the desired noise profile P. The latter may include
a common translation. -/
theorem broad_limit (f : ℕ → Cutoff m) (L : AddSubgroup (Pair m)) (hL : 0 < L.index)
    (q : Fin m → ℕ) [∀ j, NeZero (q j)] (ν : Law Ω) (X Y : Ω → Digits q)
    {N : ℕ → Profile} {P : Profile} {a : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (hfull : ∀ n, Differences (fun k => entries ((f n).grid ⊤ k)) (shift ∘ a n) (N n))
    (hcut : Differences N (shift ∘ t) P)
    {x : ℕ → ℕ → ℝ} {y : ℕ → ℝ} {b : ℝ}
    (cells : ∀ n k, TypeRate (entries (lifted ((f n).grid L k) (diagonal q) ν
      (digits q ∘ X) (digits q ∘ Y))) (x n k))
    (hx : ∀ n, Tendsto (x n) atTop (𝓝 (y n))) (hy : Tendsto y atTop (𝓝 b)) :
    LimitingRate (add (correction L (diagonal q) ν (digits q ∘ X) (digits q ∘ Y)) P) b := by
  let E := correction L (diagonal q) ν (digits q ∘ X) (digits q ∘ Y)
  let A := fun n => add E (N n)
  have hA (n) : LimitingRate (A n) (y n) :=
    (lattice_lift (f n) L hL q ν X Y).1.limit (hfull n) (cells n) (hx n)
  have he : Differences A N E := by
    constructor <;> simp only [A, add, add_sub_cancel_right] <;> exact tendsto_const_nhds
  exact (he.trans hcut).pass hA hy

end C3c.LayerR.R2
