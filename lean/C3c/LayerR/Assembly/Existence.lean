module

public import C3c.LayerR.Assembly.TopClass
public import C3c.Cond292.Integer

/-! The rate predicates are inhabited. Full cells of the R1 sampling have
test entropy bounded below when 2b < J, and every rate lies in [0,2], so
each limit in `BroadRate` exists along a subsequence. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 Filter Topology
open scoped Classical

section Entropy
variable {Ω A : Type} [Fintype Ω] (μ : Law Ω)

lemma mass_lt_one {X : Ω → A} {i j : Ω} (h : X j ≠ X i) : μ.mass X (X i) < 1 := by
  rw [← μ.total]
  refine Finset.sum_lt_sum (fun l _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
  · split
    · exact le_rfl
    · exact (μ.pos l).le
  · rw [ite_eq_right h]
    exact μ.pos j

lemma mass_le_one (X : Ω → A) (a : A) : μ.mass X a ≤ 1 := by
  rw [← μ.total]
  refine Finset.sum_le_sum fun l _ => ?_
  split
  · exact le_rfl
  · exact (μ.pos l).le

lemma H_nonneg (X : Ω → A) : 0 ≤ μ.H X :=
  Finset.sum_nonneg fun l _ => mul_nonneg (μ.pos l).le (neg_nonneg.mpr
    (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (μ.mass_nonneg _ _) (mass_le_one μ X _))
      (Real.log_pos (by norm_num)).le))

lemma H_pos {X : Ω → A} {i j : Ω} (h : X i ≠ X j) : 0 < μ.H X := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine Finset.sum_pos' (fun l _ => mul_nonneg (μ.pos l).le ?_)
    ⟨i, Finset.mem_univ _, mul_pos (μ.pos i) ?_⟩
  · exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (μ.mass_nonneg _ _) (mass_le_one μ X _)) h₂.le)
  · exact neg_pos.mpr (div_neg_of_neg_of_pos
      (Real.log_neg (μ.mass_pos X i) (mass_lt_one μ h.symm)) h₂)

lemma joint_tests [AddCommGroup A] (S T : Ω → A) :
    (profile μ S T).J ≤ 2 * (profile μ S T).M := by
  have h := R4.subadd μ S T
  have h₁ : (profile μ S T).s ≤ (profile μ S T).M := le_max_of_le_left (le_max_left ..)
  have h₂ : (profile μ S T).t ≤ (profile μ S T).M := le_max_of_le_left (le_max_right ..)
  change μ.H (fun i => (S i,T i)) ≤ _
  change μ.H S ≤ _ at h₁
  change μ.H T ≤ _ at h₂
  linarith

/-- Positive rational laws are dense among the laws on a fixed support. -/
lemma rational_approx : ∃ ν : ℕ → Law Ω,
    (∀ j, ∃ D : ℕ, 0 < D ∧ ∃ k : Ω → ℕ, ∀ i, (k i : ℝ) = D * (ν j).p i) ∧
    ∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (μ.p i)) := by
  have hne : Nonempty Ω := by
    by_contra! h
    simpa using μ.total
  let k (j : ℕ) (i : Ω) := ⌊μ.p i * (j:ℝ)⌋₊ + 1
  let D (j : ℕ) := ∑ i, k j i
  have hD (j) : 0 < D j := Finset.sum_pos (fun _ _ => Nat.succ_pos _) Finset.univ_nonempty
  have hD' (j) : (0:ℝ) < D j := by exact_mod_cast hD j
  let ν (j : ℕ) : Law Ω := {
    p := fun i => (k j i : ℝ) / D j
    pos := fun i => div_pos (by exact_mod_cast Nat.succ_pos _) (hD' j)
    total := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact div_self (hD' j).ne' }
  refine ⟨ν, fun j => ⟨D j, hD j, k j, fun i => ?_⟩, fun i => ?_⟩
  · exact (mul_div_cancel₀ _ (hD' j).ne').symm
  · have hk (i) : Tendsto (fun j : ℕ => (k j i : ℝ) / j) atTop (𝓝 (μ.p i)) := by
      have h₁ := (tendsto_nat_floor_mul_div_atTop (μ.pos i).le).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      have h₂ := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [k, Function.comp_def, Nat.cast_add, Nat.cast_one, add_div, add_zero]
        using h₁.add h₂
    have hs : Tendsto (fun j : ℕ => (D j : ℝ) / j) atTop (𝓝 1) := by
      rw [← μ.total]
      simp only [D, Nat.cast_sum, Finset.sum_div]
      exact tendsto_finsetSum _ fun i _ => hk i
    have h := (hk i).div hs one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    exact div_div_div_cancel_right₀ (by exact_mod_cast hj.ne') _ _

end Entropy

section Cells
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime] {s : R1.Source ι p}

lemma uniform_joint (c : Cell) {A : Type} {X : Fin c.q → A} (h : Function.Injective X) :
    c.uniform.H X = log₂ c.q := by
  have hm (i) : c.uniform.mass X (X i) = 1 / c.q := by
    simp [Law.mass, h.eq_iff, Cell.uniform]
  unfold Law.H
  simp_rw [hm]
  rw [← Finset.sum_mul, c.uniform.total, one_mul, one_div]
  unfold log₂
  rw [Real.log_inv]
  ring

omit [Fact p.Prime] in
/-- Distinct edges have distinct pairs, so half the cell size is a test bound. -/
lemma full_test (B : R1.Batch s) (d : B.Draw) :
    let c := B.cell d (B.allEdges d)
    c.R ≤ 2 * c.test := by
  intro c
  let U : Fin c.q → Cond292.Vec B.n := fun i => B.read s.S (B.enum d ((B.allEdges d).e i))
  let V : Fin c.q → Cond292.Vec B.n := fun i => B.read s.T (B.enum d ((B.allEdges d).e i))
  have hi : Function.Injective fun i => (U i, V i) := by
    intro i j h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    apply (B.allEdges d).e.injective
    apply (B.enum d).injective
    apply Subtype.ext
    apply Subtype.ext
    funext l
    exact s.joint (Prod.ext (congrFun h₁ l) (congrFun h₂ l))
  have h := joint_tests c.uniform U V
  change c.uniform.H (fun i => (U i, V i)) ≤ 2 * c.M at h
  replace h := (uniform_joint c hi).symm.trans_le h
  unfold Cell.R Cell.test
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

/-- Every rational source has a restricted rate at each hash rate b < J/2.
The witness keeps the whole cell and satisfies all count estimates. -/
theorem restricted_exists (s : R1.Source ι p) {m : ℕ} (hm : 0 < m) (k : ι → ℕ)
    (hk : ∀ i, (k i : ℝ) = m * s.μ.p i) {b : ℝ} (hb : 0 ≤ b) (hJ : 2 * b < s.P.J) :
    ∃ x ∈ Set.Icc (0:ℝ) 2, Restricted s x := by
  let A := R1.batches s m hm k hk b
  have hn := R1.batches_diverge (s := s) m hm k hk b
  have hl := R1.batches_length (s := s) m hm k hk b hb
  obtain ⟨d,hd⟩ := R1.sample A hn hl
  let c := fun i => (A i).cell (d i) ((A i).allEdges (d i))
  let δ := (s.P.J - 2*b) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  have ht : ∀ᶠ i in atTop, δ ≤ (c i).test := by
    filter_upwards [R1.full_counts A hl d hd (2*δ) (by positivity)] with i hi
    have h₁ : s.P.J - 2*b - 2*δ ≤ (c i).R := hi.1
    have h₂ : (c i).R ≤ 2 * (c i).test := full_test (A i) (d i)
    unfold δ at h₁ ⊢
    linarith
  have hr : ∀ᶠ i in atTop, (c i).out / (c i).test ∈ Set.Icc (0:ℝ) 2 := by
    filter_upwards [ht] with i hi
    have hp := hδ.trans_le hi
    have h₀ : 0 ≤ (c i).out := div_nonneg (H_nonneg _ _) (Nat.cast_nonneg _)
    exact ⟨div_nonneg h₀ hp.le, (div_le_iff₀ hp).mpr
      ((c i).output_joint.trans (full_test (A i) (d i)))⟩
  obtain ⟨x,hx,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' hr.frequently
  have hf := hφ.tendsto_atTop
  refine ⟨x, hx, fun i => A (φ i), b, δ, fun i => d (φ i),
    fun i => (A (φ i)).allEdges (d (φ i)), hb, hδ, hn.comp hf, hl.comp hf,
    .inr fun η hη => hf.eventually (hd η hη), hf.eventually ht, ?_, hlim⟩
  apply tendsto_const_nhds.congr
  intro i
  exact (sub_self _).symm

end Cells

section Tables
variable {Ω : Type} [Fintype Ω] {m : ℕ}

abbrev vecTable (μ : Law Ω) (S T : Ω → Vec m) : Table where
  Ω := Ω
  G := Vec m
  μ := μ
  S := S
  T := T

lemma form_map {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (a : Row)
    (x y : A) : a.form (f x, f y) = f (a.form (x,y)) := by
  cases a
  · rfl
  · rfl
  · exact (map_add f x y).symm
  · exact (map_sub f x y).symm
  · change f x - 2 • f y = f (x - 2 • y)
    rw [map_sub, map_nsmul]

/-- Encode the five alphabets in ℤ and merge atoms with the same pair. -/
theorem encoded_exists (μ ν : Law Ω) (S T : Ω → Vec m) {D : ℕ} (hD : 0 < D) (k : Ω → ℕ)
    (hk : ∀ i, (k i : ℝ) = D * ν.p i) {i₀ j₀ : Ω} (hne : (S i₀,T i₀) ≠ (S j₀,T j₀)) :
    ∃ x ∈ Set.Icc (0:ℝ) 2, Encoded (vecTable μ S T) ν x := by
  let F := fun i => (S i,T i)
  let I := Set.range F
  let : Fintype I := Fintype.ofFinite I
  let e : Ω → I := fun i => ⟨F i, i, rfl⟩
  let μ' : Law I := {
    p := ν.mass e
    pos := by rintro ⟨_,i,rfl⟩; exact ν.mass_pos e i
    total := ν.total_mass e }
  let s₀ := ({.s,.t,.plus,.minus,.target} : Finset Row).biUnion
    fun a => Finset.univ.image fun i => a.form (F i)
  have hs (a : Row) (i : Ω) : a.form (F i) ∈ s₀ :=
    Finset.mem_biUnion.mpr ⟨a, by cases a <;> simp,
      Finset.mem_image_of_mem (fun i => a.form (F i)) (Finset.mem_univ i)⟩
  obtain ⟨f,hf⟩ := Cond292.encode s₀
  let S' : I → ℤ := fun x => f x.val.1
  let T' : I → ℤ := fun x => f x.val.2
  have hj : Function.Injective fun x => (S' x,T' x) := by
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Subtype.ext (Prod.ext (hf (hs .s i) (hs .s j) h₁) (hf (hs .t i) (hs .t j) h₂))
  obtain ⟨p,hp,s,hμ,hS,hT⟩ := R1.source_of_law μ' S' T' hj
  have : Fact p.Prime := ⟨hp⟩
  have hJ : 0 < s.P.J := by
    change 0 < s.μ.H fun x => (s.S x,s.T x)
    apply H_pos s.μ (i := e i₀) (j := e j₀)
    rw [hS,hT]
    exact fun h => hne (congrArg Subtype.val (hj h))
  have hk' (x : I) : ((∑ i, if e i = x then k i else 0 : ℕ) : ℝ) = D * s.μ.p x := by
    rw [hμ]
    change _ = D * ν.mass e x
    simp only [Law.mass, Finset.mul_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, hk,
      mul_ite, mul_zero]
  obtain ⟨x,hx,hr⟩ := restricted_exists s hD _ hk' (b := s.P.J/4) (by linarith) (by linarith)
  refine ⟨x, hx, I, inferInstance, p, inferInstance, s, e, fun i => by rw [hμ], ?_, hr⟩
  intro a i j
  rw [hS,hT]
  change a.form (f (S i), f (T i)) = a.form (f (S j), f (T j)) ↔ _
  rw [form_map, form_map]
  exact ⟨fun h => hf (hs a i) (hs a j) h, congrArg f⟩

/-- A finite parent with at least two outputs has a rate. -/
theorem finiteRate_exists (μ : Law Ω) (S T : Ω → Vec m) {i₀ j₀ : Ω}
    (hne : (S i₀,T i₀) ≠ (S j₀,T j₀)) :
    ∃ x ∈ Set.Icc (0:ℝ) 2, FiniteRate (vecTable μ S T) x := by
  obtain ⟨ν,hν,ht⟩ := rational_approx μ
  have h (j) : ∃ x ∈ Set.Icc (0:ℝ) 2, Encoded (vecTable μ S T) (ν j) x := by
    obtain ⟨D,hD,k,hk⟩ := hν j
    exact encoded_exists μ (ν j) S T hD k hk hne
  choose x hx he using h
  obtain ⟨r,hr,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hx
  exact ⟨r, hr, ν ∘ φ, x ∘ φ, fun i => (ht i).comp hφ.tendsto_atTop, fun j => he _, hlim⟩

end Tables

/-- At every cutoff the sampled lattice contains a nonzero point near the
origin once the mesh is fine. -/
lemma Lift.distinct (b : Lift) (n : ℕ) : ∃ k₀, ∀ k ≥ k₀, ∃ i j : (b.sample n k).I,
    (b.sample n k).val i ≠ (b.sample n k).val j := by
  let z : Pair b.m := b.L.index • (Pi.single ⟨0,b.hm⟩ 1, 0)
  have hz : z ∈ b.L := b.L.nsmul_index_mem _
  have hz' : z ≠ 0 := by
    intro h
    have h' := congrFun (congrArg Prod.fst h) ⟨0,b.hm⟩
    simp [z, b.index.ne'] at h'
  have hp : Tendsto (fun k => point k z) atTop (𝓝 0) := by
    have hk : Tendsto K atTop atTop :=
      tendsto_atTop_mono (fun k => (le_add_of_nonneg_right zero_le_one : (k:ℝ) ≤ K k))
        tendsto_natCast_atTop_atTop
    have h := (tendsto_inv_atTop_zero.comp hk).smul_const
      (((fun j => (z.1 j : ℝ)), (fun j => (z.2 j : ℝ))) : Space b.m)
    rwa [zero_smul] at h
  have hf := (((b.f n).cont.tendsto 0).comp hp).eventually (lt_mem_nhds (b.f n).centre)
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp hf
  have hne : Nonempty b.Ω := by
    by_contra! h
    simpa using b.μ.total
  obtain ⟨o⟩ := hne
  refine ⟨k₀, fun k hk => ?_⟩
  have h₀ : point k (0 : Pair b.m) = 0 := norm_eq_zero.mp (by simp [point_norm])
  refine ⟨(o,⟨0,(b.f n).mem_atoms.mpr ⟨b.L.zero_mem, h₀.symm ▸ (b.f n).centre⟩⟩),
    (o,⟨z,(b.f n).mem_atoms.mpr ⟨hz,hk₀ k hk⟩⟩), fun h => hz' ?_⟩
  have he : (diagonal b.q).prodMap (diagonal b.q) 0 =
      (diagonal b.q).prodMap (diagonal b.q) z := add_left_cancel h
  have h₁ : diagonal b.q 0 = diagonal b.q z.1 := congrArg Prod.fst he
  have h₂ : diagonal b.q 0 = diagonal b.q z.2 := congrArg Prod.snd he
  exact (Prod.ext (diagonal_inj b.q h₁) (diagonal_inj b.q h₂)).symm

/-- `BroadRate` is satisfiable for every lift, with no class condition.
In particular the hypotheses hx of the three main theorems are not vacuous. -/
theorem Lift.exists_broadRate (b : Lift) : ∃ x ∈ Set.Icc (0:ℝ) 2, BroadRate b.tables x := by
  choose k₀ hk₀ using b.distinct
  have h (n j : ℕ) : ∃ x ∈ Set.Icc (0:ℝ) 2, FiniteRate (b.tables n (k₀ n + j)) x := by
    obtain ⟨i,i',hne⟩ := hk₀ n (k₀ n + j) (Nat.le_add_right ..)
    exact finiteRate_exists (b.sample n (k₀ n + j)).law
      (fun i => ((b.sample n (k₀ n + j)).val i).1)
      (fun i => ((b.sample n (k₀ n + j)).val i).2) hne
  choose x hx hr using h
  choose y hy φ hφ ht using fun n => isCompact_Icc.tendsto_subseq (hx n)
  obtain ⟨r,hr',ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq hy
  exact ⟨r, hr', ψ, fun i j => k₀ (ψ i) + φ (ψ i) j, fun i j => x (ψ i) (φ (ψ i) j), y ∘ ψ,
    hψ.tendsto_atTop,
    fun i => tendsto_atTop_mono (fun _ => Nat.le_add_left ..) (hφ (ψ i)).tendsto_atTop,
    fun i j => hr _ _, fun i => ht (ψ i), hlim⟩

/-- Two independent fair bits, one coordinate and standard Gaussian noise. -/
def bitLift : Lift where
  m := 1
  hm := le_rfl
  Ω := ZMod 2 × ZMod 2
  μ := R2.uniform (ZMod 2 × ZMod 2)
  q := fun _ => 2
  nz := fun _ => ⟨two_ne_zero⟩
  X := fun i _ => i.1
  Y := fun i _ => i.2
  L := ⊤
  index := by simp
  C := 1
  pd := Matrix.PosDef.one
  f := (exists_cutoffs (1 : R3.Covariance 1)).choose
  bound := (exists_cutoffs (1 : R3.Covariance 1)).choose_spec.1
  approx := (exists_cutoffs (1 : R3.Covariance 1)).choose_spec.2

/-- One lift satisfies the hypotheses of all three main theorems. -/
theorem bitLift_classes : bitLift.binaryClass ∧ bitLift.excessClass ∧
    (∃ a ≤ 0, ProductFamily bitLift.tables a) ∧ ∃ x, BroadRate bitLift.tables x := by
  let μ := bitLift.μ
  let X : bitLift.Ω → Bits 1 := bitLift.X
  let Y : bitLift.Ω → Bits 1 := bitLift.Y
  have hc := top_classes bitLift rfl
  refine ⟨hc.1.mpr ?_, hc.2.1.mpr ?_, ProductFamily.of_top bitLift rfl ?_, ?_⟩
  · change Bin μ X Y (1/50000) 1
    refine ⟨1, AddMonoidHom.id _, ?_⟩
    have h₁ : μ.H (fun i => (X i, (Y i, X i - Y i))) = μ.H (fun i => (Y i, X i - Y i)) :=
      μ.equiv fun i j => by simp only [Prod.mk.injEq]; grind
    have h₂ : μ.H (fun i => (Y i, (X i, X i - Y i))) = μ.H (fun i => (X i, X i - Y i)) :=
      μ.equiv fun i j => by simp only [Prod.mk.injEq]; grind
    simp only [Law.cond, AddMonoidHom.id_apply, h₁, h₂, sub_self]
    norm_num
  · change (profile μ X Y).E ≤ 2 * (1:ℕ)
    have hD : μ.H (fun i => X i - 2 • Y i) ≤ log₂ (Fintype.card (Bits 1)) := μ.H_le_card _
    have hs : 0 ≤ μ.H X := H_nonneg μ X
    have ht : 0 ≤ μ.H Y := H_nonneg μ Y
    have h₂ : log₂ (Fintype.card (Bits 1)) = 1 := by
      have h : Fintype.card (Bits 1) = 2 := by simp [ZMod.card]
      rw [h, log₂, Nat.cast_ofNat]
      exact div_self (Real.log_pos (by norm_num)).ne'
    change μ.H (fun i => X i - 2 • Y i) - (μ.H X + μ.H Y)/2 ≤ _
    rw [h₂] at hD
    rw [Nat.cast_one]
    linarith only [hD,hs,ht]
  · change ProdClass μ X Y 1
    refine ⟨1, by norm_num, .leaf zero_le_one (.inl ⟨1, AddMonoidHom.id _, by norm_num, ?_⟩)⟩
    have h₁ : μ.H (fun i => (X i, X i)) = μ.H X := μ.equiv fun i j => by simp
    change μ.H (fun i => (X i, X i)) - μ.H X ≤ _
    rw [h₁]
    norm_num
  · obtain ⟨x,_,hx⟩ := bitLift.exists_broadRate
    exact ⟨x,hx⟩

end C3c.LayerR.Assembly
