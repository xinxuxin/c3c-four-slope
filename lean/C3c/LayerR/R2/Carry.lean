module

public import C3c.LayerR.R2.Dither

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology Real
open scoped Classical

variable {X Y W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]


variable {Λ : AddSubgroup W} {p q : ℕ → Sample W} {u s : ℕ → ℝ} {F : W →+ G}

lemma Mesh.on_lattice (hΛ : 0 < Λ.index) (hm : Mesh Λ p q u)
    (hs : ∀ᶠ k in atTop, 0 < s k) (hb : Boxes p F u s) :
    (∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop, ∀ x, u k * (q k).mass x ≤ M) ∧
    ∀ z ∈ Λ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x,
      |u k * (q k).mass (x + z) - u k * (q k).mass x| ≤ ε := by
  let : Finite (W ⧸ Λ) := Nat.finite_of_card_ne_zero hΛ.ne'
  let := Fintype.ofFinite (W ⧸ Λ)
  let c : ℝ := (1/2) / Fintype.card (W ⧸ Λ)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨a, ha⟩ := hm.factor
  have hl : ∀ᶠ k in atTop, c < a k := by
    filter_upwards [(hm.normalizer ha hs hb).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with k h
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < Fintype.card (W ⧸ Λ))).mpr
    rw [mul_comm]
    exact h
  constructor
  · obtain ⟨M,hM⟩ := hm.bounded
    refine ⟨(|M|+1)/c, by positivity, ?_⟩
    filter_upwards [hl, ha, hM, hm.pos] with k hk hh hp hu
    intro x
    apply (le_div_iff₀ hc).mpr
    refine (mul_le_mul_of_nonneg_left hk.le
      (mul_nonneg hu.le (show 0 ≤ (q k).mass x from (q k).law.mass_nonneg _ _))).trans ?_
    rw [mul_assoc, mul_comm _ (a k), hh.2]
    split
    · exact (hp x).trans ((le_abs_self M).trans (by linarith))
    · rw [mul_zero]; positivity
  · intro z hz ε he
    filter_upwards [hl, ha, hm.shifts z (c*ε) (by positivity)] with k hk hh hp
    intro x
    apply le_of_mul_le_mul_left _ hh.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk.le he.le)
    rw [← abs_of_pos hh.1, ← abs_mul, mul_sub, mul_left_comm (a k), hh.2,
      mul_left_comm (a k), hh.2, Λ.add_mem_cancel_right hz]
    split
    · exact hp x
    · simp [mul_nonneg hc.le he.le]

-- Match the equality used by Law.mass and Sample.supp.
local instance (priority := high) : DecidableEq (X × Y) := fun _ _ => Classical.propDecidable _

def carried (μ : Law Ω) (r : Sample W) (z : Ω → W) :=
  mix μ r fun i x => (i, x + z i)

lemma carried_mass (μ : Law Ω) (r : Sample W) (z : Ω → W) (i : Ω) (x : W) :
    (carried μ r z).mass (i,x) = μ.p i * r.mass (x - z i) := by
  change (∑ j : Ω × r.I, if (j.1, r.val j.2 + z j.1) = (i,x)
    then μ.p j.1 * r.law.p j.2 else 0) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [Sample.mass, Law.mass, Finset.mul_sum, eq_sub_iff_add_eq]
  · intro j _ hj
    simp [hj]
  · simp

lemma prob_le (μ : Law Ω) (i : Ω) : μ.p i ≤ 1 := by
  rw [← μ.total]
  exact Finset.single_le_sum (f := μ.p) (fun j _ => (μ.pos j).le) (Finset.mem_univ i)

lemma carry_box (μ : Law Ω) (r : Sample W) (z : Ω → W) (B : Finset W)
    (h : ∀ i, ∀ x ∈ r.supp, x + z i ∈ B) :
    (carried μ r z).supp ⊆ Finset.univ ×ˢ B := by
  intro x hx
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _, h i _ (Sample.mem.mpr (r.law.mass_pos r.val j))⟩

lemma carry_limit (μ : Law Ω) (tag : Ω → X) (z : Ω → W) (hz : ∀ i, z i ∈ Λ)
    (hΛ : 0 < Λ.index) (hm : Mesh Λ p q u)
    (hs : ∀ᶠ k in atTop, 0 < s k) (hb : Boxes p F u s) :
    let f := fun x : Ω × W => (tag x.1, F x.2)
    Tendsto (fun k => ((carried μ (q k) z).map f).H -
      ((carried μ (q k) 0).map f).H) atTop (𝓝 0) := by
  intro f
  obtain ⟨⟨M,hM,hbnd⟩,hshift⟩ := hm.on_lattice hΛ hs hb
  obtain ⟨C,hC,hB⟩ := hb (insert 0 (Finset.univ.image z))
  let N : ℝ := Fintype.card Ω
  have hn : 0 < N := by
    have : Nonempty Ω := by
      by_contra! h
      simpa using μ.total
    unfold N; positivity
  apply project_entropy f hm.pos hs _ _ (mul_pos hn hC)
  · filter_upwards [hB, hm.support] with k hk hq
    obtain ⟨B,hsub,ho,hf⟩ := hk
    refine ⟨Finset.univ ×ˢ B, carry_box _ _ _ _ ?_, carry_box _ _ _ _ ?_, ?_, ?_⟩
    · exact fun i x hx => hsub _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))) x (hq x hx).2
    · exact fun i x hx => hsub 0 (by simp) x (hq x hx).2
    · have hle : (Finset.univ ×ˢ B).image f ⊆
          (Finset.univ.image tag) ×ˢ (B.image F) := by
        intro y hy
        obtain ⟨⟨i,x⟩,hx,rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
          Finset.mem_image_of_mem _ (Finset.mem_product.mp hx).2⟩
      have hcard := (Finset.card_le_card hle).trans
        ((Finset.card_product _ _).le.trans (Nat.mul_le_mul_right _ Finset.card_image_le))
      rw [Finset.card_univ] at hcard
      rw [mul_assoc]
      exact (show _ ≤ N * (B.image F).card by unfold N; exact_mod_cast hcard).trans
        (mul_le_mul_of_nonneg_left ho hn.le)
    · intro y
      have hle : ((Finset.univ ×ˢ B).filter fun x => f x = y) ⊆
          (Finset.univ : Finset Ω) ×ˢ (B.filter fun x => F x = y.2) := by
        intro x hx
        obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hx).2, congrArg Prod.snd he⟩⟩
      have hc := Finset.card_le_card hle
      rw [Finset.card_product, Finset.card_univ] at hc
      have hpos : 0 ≤ s k := nonneg_of_mul_nonneg_right
        ((Nat.cast_nonneg _).trans ho) hC
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : (_ : ℝ) ≤ _) hpos).trans ?_
      rw [Nat.cast_mul, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf _) hn.le
  · intro ε he
    filter_upwards [eventually_all.mpr (fun i => hshift _ (Λ.neg_mem (hz i)) ε he)] with k hk
    rintro ⟨i,x⟩
    rw [carried_mass, carried_mass, Pi.zero_apply, sub_zero, sub_eq_add_neg x,
      mul_left_comm (u k), mul_left_comm (u k), ← mul_sub, abs_mul, abs_of_pos (μ.pos i)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (prob_le μ i)).trans (hk i x)
  · refine ⟨M, ?_⟩
    filter_upwards [hbnd, hm.pos] with k hk hu
    rintro ⟨i,x⟩
    rw [carried_mass, mul_left_comm]
    exact (mul_le_of_le_one_left (mul_nonneg hu.le ((q k).law.mass_nonneg _ _))
      (prob_le μ i)).trans (hk _)
