module

public import C3c.LayerR.R2.Continuity

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology Real
open scoped Classical

variable {X Y W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]


/-- Averaging a lattice law over representatives of all source cosets. -/
def uniform (I : Type) [Fintype I] [Nonempty I] : Law I where
  p _ := (Fintype.card I : ℝ)⁻¹
  pos _ := by positivity
  total := by simp [Fintype.card_ne_zero]

variable (Λ : AddSubgroup W) [Fintype (W ⧸ Λ)]

def rep (c : W ⧸ Λ) : W := Quotient.out c

omit [Fintype (W ⧸ Λ)] in
lemma rep_eq (c : W ⧸ Λ) : QuotientAddGroup.mk' Λ (rep Λ c) = c :=
  Quotient.out_eq' c

def spread (q : Sample W) :=
  mix (uniform (W ⧸ Λ)) q fun c x => rep Λ c + x

omit [Fintype (W ⧸ Λ)] in
lemma Sample.outside {q : Sample W} (hq : ∀ x ∈ q.supp, x ∈ Λ)
    {x : W} (h : x ∉ Λ) : q.mass x = 0 := by
  have hm : x ∉ q.supp := fun e => h (hq x e)
  exact le_antisymm (not_lt.mp (mt Sample.mem.mpr hm)) (q.law.mass_nonneg _ _)

lemma spread_mass (q : Sample W) (hq : ∀ x ∈ q.supp, x ∈ Λ) (x : W) :
    (spread Λ q).mass x = (Fintype.card (W ⧸ Λ) : ℝ)⁻¹ *
      q.mass (x - rep Λ (QuotientAddGroup.mk' Λ x)) := by
  let c := QuotientAddGroup.mk' Λ x
  change (∑ i : (W ⧸ Λ) × q.I,
    if rep Λ i.1 + q.val i.2 = x then (Fintype.card (W ⧸ Λ) : ℝ)⁻¹ * q.law.p i.2 else 0) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
  · unfold Sample.mass Law.mass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_zero, eq_sub_iff_add_eq, add_comm (q.val j), c]
  · intro d _ hd
    apply Finset.sum_eq_zero
    intro j _
    apply ite_eq_right
    intro he
    have hmem := hq (q.val j) (Sample.mem.mpr (q.law.mass_pos q.val j))
    apply hd
    unfold c
    rw [← he, map_add, rep_eq, QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff _).mpr hmem, add_zero]
  · simp

variable {Λ} {p q : ℕ → Sample W} {u s : ℕ → ℝ}

omit [Fintype (W ⧸ Λ)] in
lemma Mesh.support (hm : Mesh Λ p q u) :
    ∀ᶠ k in atTop, ∀ x ∈ (q k).supp, x ∈ Λ ∧ x ∈ (p k).supp := by
  filter_upwards [hm.restrict] with k hk
  obtain ⟨a,ha,he⟩ := hk
  intro x hx
  have h := mul_pos ha (Sample.mem.mp hx)
  rw [he] at h
  split at h
  · exact ⟨by assumption, Sample.mem.mpr h⟩
  · exact absurd h (lt_irrefl _)

lemma Mesh.cover (hm : Mesh Λ p q u) :
    ∀ᶠ k in atTop, ∀ B : Finset W, (∀ z ∈ insert 0 (Finset.univ.image (rep Λ)),
      ∀ x ∈ (p k).supp, x + z ∈ B) → (p k).supp ⊆ B ∧ (spread Λ (q k)).supp ⊆ B := by
  filter_upwards [hm.support] with k hk
  intro B hB
  constructor
  · exact fun x hx => by simpa using hB 0 (by simp) x hx
  · intro x hx
    obtain ⟨⟨c,i⟩,_,rfl⟩ := Finset.mem_image.mp hx
    change rep Λ c + (q k).val i ∈ B
    rw [add_comm]
    exact hB _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ c))) _
      (hk _ (Sample.mem.mpr ((q k).law.mass_pos (q k).val i))).2

omit [Fintype (W ⧸ Λ)] in
lemma Mesh.factor (hm : Mesh Λ p q u) :
    ∃ a : ℕ → ℝ, ∀ᶠ k in atTop, 0 < a k ∧ ∀ x,
      a k * (q k).mass x = if x ∈ Λ then (p k).mass x else 0 := by
  refine ⟨fun k => Classical.epsilon fun a : ℝ => 0 < a ∧ ∀ x,
    a * (q k).mass x = if x ∈ Λ then (p k).mass x else 0, ?_⟩
  filter_upwards [hm.restrict] with k hk using Classical.epsilon_spec hk

lemma Mesh.spread_approx (hm : Mesh Λ p q u) {a : ℕ → ℝ}
    (ha : ∀ᶠ k in atTop, 0 < a k ∧ ∀ x,
      a k * (q k).mass x = if x ∈ Λ then (p k).mass x else 0)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x, |u k * (p k).mass x -
      u k * (Fintype.card (W ⧸ Λ) * a k * (spread Λ (q k)).mass x)| ≤ ε := by
  have h := eventually_all.mpr (fun c => hm.shifts (-rep Λ c) ε he)
  filter_upwards [ha, hm.support, h] with k hk hq hh
  intro x
  let c := QuotientAddGroup.mk' Λ x
  have hx : x - rep Λ c ∈ Λ := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' Λ _ = 0
    rw [map_sub, rep_eq, sub_self]
  rw [spread_mass Λ _ (fun y hy => (hq y hy).1), show QuotientAddGroup.mk' Λ x = c from rfl,
    show ∀ t : ℝ, (Fintype.card (W ⧸ Λ) : ℝ) * a k *
      ((Fintype.card (W ⧸ Λ) : ℝ)⁻¹ * t) = a k * t from fun t => by field_simp,
    hk.2, ite_eq_left hx, abs_sub_comm, sub_eq_add_neg x]
  exact hh c x

lemma Mesh.normalizer (hm : Mesh Λ p q u) {a : ℕ → ℝ}
    (ha : ∀ᶠ k in atTop, 0 < a k ∧ ∀ x,
      a k * (q k).mass x = if x ∈ Λ then (p k).mass x else 0)
    {F : W →+ G} (hs : ∀ᶠ k in atTop, 0 < s k) (hb : Boxes p F u s) :
    Tendsto (fun k => (Fintype.card (W ⧸ Λ) : ℝ) * a k) atTop (𝓝 1) := by
  obtain ⟨C,hC,hB⟩ := hb (insert 0 (Finset.univ.image (rep Λ)))
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hm.pos, hs, hm.cover, hB, hm.spread_approx ha (ε / 2 / (C*C))
    (by positivity)] with k hk hl hcov hb' h
  obtain ⟨B,hsub,ho,hf⟩ := hb'
  obtain ⟨hp,hq⟩ := hcov B hsub
  have hc := box_card hl hC ho hf hk
  have h' := sum_error one_pos hk (show 0 ≤ ε / 2 / (C*C) by positivity)
    (show (B.card : ℝ) * 1 ≤ C*C * u k by simpa using hc) (p k).mass
    (fun x => Fintype.card (W ⧸ Λ) * a k * (spread Λ (q k)).mass x) h
  rw [(p k).total hp, ← Finset.mul_sum, (spread Λ (q k)).total hq, mul_one, one_mul, mul_one,
    mul_div_cancel₀ _ (by positivity), abs_sub_comm] at h'
  rw [Real.dist_eq]
  exact h'.trans_lt (half_lt_self he)

lemma Mesh.spread_near (hm : Mesh Λ p q u) {F : W →+ G}
    (hs : ∀ᶠ k in atTop, 0 < s k) (hb : Boxes p F u s) :
    Near u p (fun k => spread Λ (q k)) := by
  obtain ⟨a, ha⟩ := hm.factor
  obtain ⟨M,hM⟩ := hm.bounded
  let b := fun k => (Fintype.card (W ⧸ Λ) : ℝ) * a k
  have ht : Tendsto b atTop (𝓝 1) := hm.normalizer ha hs hb
  have hz : Tendsto (fun k => |b k - 1| * M) atTop (𝓝 0) := by
    simpa using (ht.sub_const 1).abs.mul_const M
  intro ε he
  filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hz.eventually (gt_mem_nhds (by positivity : 0 < ε/4)), hm.spread_approx ha (ε/4)
    (by positivity), hM, hm.pos] with k hk hk' h hm' hu
  change 1/2 < b k at hk
  change |b k - 1| * M < ε/4 at hk'
  intro x
  let r := u k * (p k).mass x
  let t := u k * (spread Λ (q k)).mass x
  have hr : 0 ≤ r := mul_nonneg hu.le ((p k).law.mass_nonneg _ _)
  have hr' : |(b k - 1) * r| ≤ ε/4 := by
    rw [abs_mul, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (hm' x) (abs_nonneg _)).trans hk'.le
  have hx : |r - b k * t| ≤ ε/4 := by
    unfold r t
    rw [mul_left_comm (b k)]
    exact h x
  change |r - t| ≤ ε
  apply le_of_mul_le_mul_left _ (show 0 < b k by linarith only [hk])
  rw [← abs_of_pos (show 0 < b k by linarith only [hk]), ← abs_mul,
    abs_of_pos (show 0 < b k by linarith only [hk]),
    show b k * (r-t) = (b k-1)*r + (r-b k*t) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hr' hx).trans
    (by linarith only [mul_le_mul_of_nonneg_right hk.le he.le]))

lemma Mesh.spread_entropy (hm : Mesh Λ p q u) {F : W →+ G}
    (hs : ∀ᶠ k in atTop, 0 < s k) (hb : Boxes p F u s) :
    Tendsto (fun k => ((p k).map F).H - ((spread Λ (q k)).map F).H) atTop (𝓝 0) := by
  obtain ⟨C,hC,hB⟩ := hb (insert 0 (Finset.univ.image (rep Λ)))
  apply project_entropy F hm.pos hs (hm.spread_near hs hb) hm.bounded hC
  filter_upwards [hm.cover, hB] with k hcov h
  obtain ⟨B,hsub,ho,hf⟩ := h
  exact ⟨B, (hcov B hsub).1, (hcov B hsub).2, ho, hf⟩
