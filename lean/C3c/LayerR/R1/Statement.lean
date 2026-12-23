module

public import C3c.LayerR.R1.Counts
public import C3c.LayerR.R1.Parameters

@[expose] public section
noncomputable section
namespace C3c.LayerR.R1
open Classes Cond292.Hash Finset Real Filter Topology
open scoped Classical

variable {Ω : Type} [Fintype Ω] {p : ℕ} [Fact p.Prime]
variable {s : Source Ω p}
namespace Batch
variable (B : Batch s)

theorem mean_score : B.mean B.score ≤ 3 := by
  have hp := B.edge_pos
  exact (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card B.Edge)).mpr B.total_score

theorem exists_draw : ∃ d : B.Draw, B.score d ≤ 3 := by
  obtain ⟨h,hh⟩ := (flat B.Hashes).E_some _ _ B.total_score
  have := Fintype.card_pos_iff.mp B.edge_pos
  have hs : ∑ i, B.score (h,i) ≤ ∑ _ : B.Edge, (3:ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    exact hh
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hs
  exact ⟨(h,i),hi⟩

omit [Fact p.Prime] in
theorem test_le (d : B.Draw) (r : B.Keep d) :
    (B.cell d r).uniform.H (B.cell d r).X ≤ (B.cell d r).M := by
  let v := fun i => (B.enum d (r.e i)).val
  let U := fun i => B.read s.S (v i)
  let V := fun i => B.read s.T (v i)
  let μ := (B.cell d r).uniform
  have hx : μ.H (B.cell d r).X ≤ μ.H (tests U V s.t) := by
    apply μ.mono
    intro i j he
    have he' : B.X (v i) = B.X (v j) := by
      unfold X
      generalize s.t = t at he ⊢
      fin_cases t <;> exact he
    exact congrArg B.code he'
  refine hx.trans ?_
  change μ.H (tests U V s.t) ≤ (profile μ U V).M
  generalize s.t = t
  fin_cases t
  · exact le_max_of_le_left (le_max_left ..)
  · exact le_max_of_le_left (le_max_right ..)
  · exact le_max_of_le_right (le_max_left ..)
  · exact le_max_of_le_right (le_max_right ..)

lemma failure_nonneg (b η : ℝ) : 0 ≤ B.failure b η := by
  unfold failure mean Cond292.Law.E
  refine div_nonneg (sum_nonneg fun h _ => mul_nonneg ((flat B.Hashes).pos h).le
    (sum_nonneg fun i _ => ?_)) (by positivity)
  dsimp only
  split <;> norm_num

lemma markov {b η c : ℝ} (h : ∀ d, B.score d ≤ c → B.passes b η d) :
    c * B.failure b η ≤ 3 := by
  refine le_trans ?_ B.mean_score
  unfold failure mean
  rw [← mul_div_assoc, ← Cond292.Law.E_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Cond292.Law.E_mono
  intro l
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  dsimp only
  split
  · rw [mul_zero]; exact B.score_nonneg _
  · next he => rw [mul_one]; exact (not_le.mp (mt (h _) he)).le

end Batch

variable (A : ℕ → Batch s) {b : ℝ}
  (hn : Tendsto (fun i => ((A i).n : ℝ)) atTop atTop)
  (hl : Tendsto (fun i => (A i).length) atTop (𝓝 b))

include hn hl

theorem eventual_counts (c η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ d : (A i).Draw, (A i).score d ≤ c → (A i).passes b η d := by
  let C := max c 1
  have hg : Tendsto (fun i => (Fintype.card Ω * (1 + log (A i).n) + log C + log 2) /
      (A i).n) atTop (𝓝 0) := by
    have h₁ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hn
    have h₂ := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
    have h₃ := (tendsto_const_nhds (x := log C)).div_atTop hn
    have h₄ := (tendsto_const_nhds (x := log 2)).div_atTop hn
    simpa only [Function.comp_def, id, add_div, mul_div_assoc, add_zero, mul_zero]
      using ((((h₁.add h₂).const_mul (Fintype.card Ω:ℝ)).add h₃).add h₄)
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [hg.eventually (ge_mem_nhds (by positivity : 0 < η/4 * log 2)),
    hl.eventually (le_mem_nhds (show b - η/4 < b by linarith))] with i hi hi'
  intro d hd
  apply (A i).passes_of_score d b η hη (show 1 ≤ C from le_max_right ..)
    (hd.trans (le_max_left ..)) hi'
  rw [mul_assoc, mul_comm ((A i).n:ℝ)]
  exact (div_le_iff₀ (by exact_mod_cast (A i).hn : (0:ℝ) < (A i).n)).mp hi

theorem high_probability (η : ℝ) (hη : 0 < η) :
    Tendsto (fun i => (A i).failure b η) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventual_counts A hn hl (4/ε) η hη] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((A i).failure_nonneg b η)]
  have hm := (A i).markov hi
  rw [div_mul_eq_mul_div] at hm
  linarith [(div_le_iff₀ hε).mp hm]

theorem sample :
    ∃ d : ∀ i, (A i).Draw, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, (A i).passes b η (d i) := by
  choose d hd using fun i => (A i).exists_draw
  exact ⟨d, fun η hη => (eventual_counts A hn hl 3 η hη).mono fun i hi => hi _ (hd i)⟩

theorem typeRate (d : ∀ i, (A i).Draw) (r : ∀ i, (A i).Keep (d i))
    (hc : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, (A i).passes b η (d i))
    (hb : 0 ≤ b) {δ x : ℝ} (hδ : 0 < δ)
    (hm : ∀ᶠ i in atTop, δ ≤ ((A i).cell (d i) (r i)).test)
    (hq : Tendsto (fun i => log₂ ((A i).slice (d i)).card / (A i).n -
      ((A i).cell (d i) (r i)).R) atTop (𝓝 0))
    (hr : Tendsto (fun i => ((A i).cell (d i) (r i)).out /
      ((A i).cell (d i) (r i)).test) atTop (𝓝 x)) : TypeRate s.P x := by
  apply TypeRate.of_counts (fun i => (A i).cell (d i) (r i))
    (fun i => (A i).Y (d i)) (fun i => (r i).e) (fun _ _ => rfl)
    _ hb hl hδ hn _ _ hq hr
  · exact hm.mono fun i hi => ⟨(A i).test_le _ _, hi⟩
  · exact fun η hη => (hc η hη).mono fun i hi => hi (r i)

omit hn in
/-- The full sampled cell loses no edges, so it also meets K11's
post-retention condition without a separate hypothesis on log loss. -/
theorem full_counts (d : ∀ i, (A i).Draw)
    (hc : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, (A i).passes b η (d i)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in atTop, ((A i).cell (d i) ((A i).allEdges (d i))).Counts s.P b η := by
  filter_upwards [hc (η/2) (by positivity), hc η hη,
    hl.eventually (ge_mem_nhds (show b < b + η/4 by linarith))] with i h₁ h₂ h₃
  let r := (A i).allEdges (d i)
  refine ((A i).cell (d i) r).retained ((A i).Y (d i)) r.e (fun _ => rfl)
    (P := s.P) (b := b) (length := (A i).length) (η := η) (h₁ r) (h₂ r) h₃ ?_
  exact (sub_self (log₂ ((A i).slice (d i)).card / (A i).n)).le.trans (by positivity)

omit hn hl in
/-- A concrete sequence from a finite rational law and prescribed hash rate.
The samples are chosen once, before quantifying over tolerances. -/
theorem concrete (μ : Classes.Law Ω) (S T : Ω → ℤ)
    (hj : Function.Injective fun x => (S x,T x))
    (m : ℕ) (hm : 0 < m) (k : Ω → ℕ) (hk : ∀ x, (k x:ℝ) = m * μ.p x)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, ∃ s : Source Ω p,
      s.μ = μ ∧ s.S = S ∧ s.T = T ∧
      ∃ A : ℕ → Batch s,
        (∀ i, (A i).n = (i+1)*m) ∧
        Tendsto (fun i => ((A i).n:ℝ)) atTop atTop ∧
        Tendsto (fun i => (A i).length) atTop (𝓝 b) ∧
        (∀ η : ℝ, 0 < η → Tendsto (fun i => (A i).failure b η) atTop (𝓝 0)) ∧
        ∃ d : ∀ i, (A i).Draw, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
          (A i).passes b η (d i) ∧
          ((A i).cell (d i) ((A i).allEdges (d i))).Counts (profile μ S T) b η := by
  obtain ⟨p,hp,s,rfl,rfl,rfl⟩ := source_of_law μ S T hj
  have prime : Fact p.Prime := ⟨hp⟩
  let A := batches s m hm k hk b
  have hn := batches_diverge m hm k hk b
  have hl := batches_length m hm k hk b hb
  obtain ⟨d,hd⟩ := sample A hn hl
  refine ⟨p,prime,s,rfl,rfl,rfl,A,fun _ => rfl,hn,hl,high_probability A hn hl,d,?_⟩
  intro η hη
  exact (hd η hη).and (full_counts A hl d hd η hη)

end C3c.LayerR.R1
