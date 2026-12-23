module

public import C3c.LayerR.R2.Defs

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology Real
open scoped Classical

variable {X Y W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]


lemma Sample.mem {p : Sample X} {x : X} : x ∈ p.supp ↔ 0 < p.mass x := by
  simp only [supp, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact p.law.mass_pos p.val i
  · contrapose!
    intro h
    simp [mass, Law.mass, h]

lemma Sample.sum (p : Sample X) {B : Finset X} (hb : p.supp ⊆ B) (f : X → ℝ) :
    ∑ x ∈ B, p.mass x * f x = ∑ i, p.law.p i * f (p.val i) := by
  simp only [mass, Law.mass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    have hi := hb (show p.val i ∈ p.supp from Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp [hi]

lemma Sample.total (p : Sample X) {B : Finset X} (hb : p.supp ⊆ B) :
    ∑ x ∈ B, p.mass x = 1 := by simpa [p.law.total] using p.sum hb (fun _ => 1)

lemma Sample.map_mass (p : Sample X) {B : Finset X} (hb : p.supp ⊆ B) (F : X → Y) (y : Y) :
    (p.map F).mass y = ∑ x ∈ B.filter (fun x => F x = y), p.mass x := by
  rw [Finset.sum_filter]
  simpa [mass, map, Law.mass] using! (p.sum hb (fun x => if F x = y then 1 else 0)).symm

def term (x : ℝ) := -(x * log x) / log 2

lemma Sample.scaled (p : Sample X) {B : Finset X} (hb : p.supp ⊆ B) {s : ℝ} (hs : 0 < s) :
    ∑ x ∈ B, term (s * p.mass x) = s * (p.H - log₂ s) := by
  have he (x : X) : term (s * p.mass x) = s * (p.mass x * (-log₂ (p.mass x) - log₂ s)) := by
    by_cases hx : p.mass x = 0
    · simp [term,hx]
    unfold term log₂
    rw [log_mul hs.ne' hx]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, p.sum hb (fun x => -log₂ (p.mass x) - log₂ s)]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.law.total, one_mul]
  rfl

/-- Uniform comparison of scaled masses. -/
def Near (s : ℕ → ℝ) (p q : ℕ → Sample X) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x, |s k * (p k).mass x - s k * (q k).mass x| ≤ ε

lemma sum_error {s u C δ : ℝ} (hs : 0 < s) (hu : 0 < u) (hd : 0 ≤ δ)
    {B : Finset X} (hb : B.card * s ≤ C * u) (p q : X → ℝ)
    (h : ∀ x, |u * p x - u * q x| ≤ δ) :
    |s * (∑ x ∈ B, p x) - s * (∑ x ∈ B, q x)| ≤ C * δ := by
  apply le_of_mul_le_mul_left _ hu
  rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu, ← mul_sub, mul_left_comm,
    ← Finset.sum_sub_distrib, Finset.mul_sum, abs_mul, abs_of_pos hs]
  calc
    _ ≤ s * (B.card * δ) := by
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hs.le
      simpa only [mul_sub, Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := B) (fun x _ => h x)
    _ = B.card * s * δ := by ring
    _ ≤ C * u * δ := mul_le_mul_of_nonneg_right hb hd
    _ = _ := by ring

lemma entropy_near {p q : ℕ → Sample X} {s : ℕ → ℝ} (hs : ∀ᶠ k in atTop, 0 < s k)
    (hn : Near s p q) {C M : ℝ} (hc : 0 < C)
    (hb : ∀ᶠ k in atTop, (∀ x, s k * (p k).mass x ≤ M) ∧
      ∃ B : Finset X, (p k).supp ⊆ B ∧ (q k).supp ⊆ B ∧ (B.card : ℝ) ≤ C * s k) :
    Tendsto (fun k => (p k).H - (q k).H) atTop (𝓝 0) := by
  have ct : Continuous term := continuous_mul_log.neg.div_const _
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (0 : ℝ) (M + 1)) ct.continuousOn
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, hu'⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2 / C) (by positivity)
  filter_upwards [hs, hb, hn 1 one_pos, hn (δ / 2) (by positivity)] with k hk hk' h1 h2
  obtain ⟨hp, B, hpB, hqB, hB⟩ := hk'
  have he' (x : X) : |term (s k * (p k).mass x) - term (s k * (q k).mass x)| ≤ ε / 2 / C := by
    rw [← Real.dist_eq]
    apply le_of_lt
    apply hu'
    · exact ⟨mul_nonneg hk.le ((p k).law.mass_nonneg _ _), (hp x).trans (by linarith)⟩
    · exact ⟨mul_nonneg hk.le ((q k).law.mass_nonneg _ _), by
        linarith only [(abs_le.mp (h1 x)).1, hp x]⟩
    · rw [Real.dist_eq]
      exact (h2 x).trans_lt (by linarith)
  rw [Real.dist_eq, sub_zero]
  apply lt_of_mul_lt_mul_left _ hk.le
  rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk, ← sub_sub_sub_cancel_right _ _ (log₂ (s k)),
    mul_sub, ← (p k).scaled hpB hk, ← (q k).scaled hqB hk, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _x ∈ B, ε / 2 / C := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ => he' x)
    _ = B.card * (ε / 2 / C) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * s k * (ε / 2 / C) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = s k * ε / 2 := by field_simp
    _ < _ := half_lt_self (by positivity)

/-- Transfer scaled mass estimates down the fibres of an arbitrary map. -/
lemma project_entropy {p q : ℕ → Sample X} {u s : ℕ → ℝ} (F : X → Y)
    (hu : ∀ᶠ k in atTop, 0 < u k) (hs : ∀ᶠ k in atTop, 0 < s k)
    (hn : Near u p q) (hm : ∃ M : ℝ, ∀ᶠ k in atTop, ∀ x, u k * (p k).mass x ≤ M)
    {C : ℝ} (hc : 0 < C)
    (hb : ∀ᶠ k in atTop, ∃ B : Finset X, (p k).supp ⊆ B ∧ (q k).supp ⊆ B ∧
      (B.image F).card ≤ C * s k ∧
      ∀ y, ((B.filter fun x => F x = y).card : ℝ) * s k ≤ C * u k) :
    Tendsto (fun k => ((p k).map F).H - ((q k).map F).H) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hm
  apply entropy_near (p := fun k => (p k).map F) (q := fun k => (q k).map F)
    (M := C * |M|) hs _ hc
  · filter_upwards [hu, hs, hb, hM] with k hk hl hB hm'
    obtain ⟨B,hp,hq,ho,hf⟩ := hB
    have sub (r : Sample X) (h : r.supp ⊆ B) : (r.map F).supp ⊆ B.image F := by
      simp only [Sample.map, Sample.supp, ← Finset.image_image]
      exact Finset.image_mono F h
    refine ⟨fun y => ?_, B.image F, sub _ hp, sub _ hq, ho⟩
    have hbound (x) : |u k * (p k).mass x - u k * 0| ≤ |M| := by
      rw [mul_zero, sub_zero, abs_of_nonneg (show 0 ≤ u k * (p k).mass x from mul_nonneg hk.le ((p k).law.mass_nonneg _ _))]
      exact (hm' x).trans (le_abs_self _)
    rw [(p k).map_mass hp]
    have he := sum_error hl hk (abs_nonneg _) (hf y) _ (fun _ => 0) hbound
    simp only [Finset.sum_const_zero, mul_zero, sub_zero] at he
    exact (le_abs_self _).trans he
  · intro ε hε
    filter_upwards [hu, hs, hb, hn (ε / C) (by positivity)] with k hk hl hB he
    obtain ⟨B,hp,hq,_,hf⟩ := hB
    intro y
    rw [(p k).map_mass hp, (q k).map_mass hq]
    exact (sum_error hl hk (by positivity) (hf y) _ _ he).trans_eq (mul_div_cancel₀ _ hc.ne')

lemma box_card {B : Finset X} {F : X → Y} {s u C : ℝ} (hs : 0 < s) (hc : 0 < C)
    (ho : (B.image F).card ≤ C * s)
    (hf : ∀ y, ((B.filter fun x => F x = y).card : ℝ) * s ≤ C * u)
    (hu : 0 < u) : (B.card : ℝ) ≤ C * C * u := by
  have he := Finset.card_eq_sum_card_fiberwise
    (show Set.MapsTo F (B : Set X) (B.image F : Set Y) from fun _ h => Finset.mem_image_of_mem _ h)
  apply le_of_mul_le_mul_right _ hs
  rw [he, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.sum_le_sum (fun y _ => hf y)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ho (by positivity : 0 ≤ C * u)).trans_eq (by ring)

end C3c.LayerR.R2
