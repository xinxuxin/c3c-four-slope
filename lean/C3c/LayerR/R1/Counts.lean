module

public import C3c.LayerR.R1.Average

@[expose] public section
noncomputable section
namespace C3c.LayerR.R1.Batch
open Classes Cond292.Hash Finset Real Filter Topology
open scoped Classical

variable {Ω : Type} [Fintype Ω] {p : ℕ} [Fact p.Prime]
  {s : Source Ω p} (B : Batch s)

omit [Fact p.Prime] in
lemma slice_pos (d : B.Draw) : 0 < (B.slice d).card :=
  card_pos.mpr ⟨d.2, by simp [slice, fiber]⟩

omit [Fact p.Prime] in
lemma same_slice (d : B.Draw) {i : B.Edge} (hi : i ∈ B.slice d) :
    B.slice (d.1,i) = B.slice d := by
  simp only [slice, fiber, mem_filter] at hi ⊢
  rw [hi.2]
  congr 1

lemma load_nonneg (h : B.Hashes) (i : B.Edge) : 0 ≤ B.load h i := by
  unfold load
  exact add_nonneg (div_nonneg (by positivity) (B.scale_pos _).le)
    (div_nonneg (by positivity) (B.scale_pos _).le)

lemma score_nonneg (d : B.Draw) : 0 ≤ B.score d :=
  div_nonneg (add_nonneg (by positivity)
    (sum_nonneg fun i _ => B.load_nonneg _ i)) (by positivity)

variable (d : B.Draw) {c : ℝ}

lemma expenses (h : B.score d ≤ c) :
    (Fintype.card B.Edge:ℝ) ≤ c * (B.slice d).card * B.Q^2 ∧
    ∑ i ∈ B.slice d, B.load d.1 i ≤ c * (B.slice d).card := by
  have hn := B.slice_pos d
  have hq := B.Q_pos
  have he := (div_le_iff₀ (by positivity : (0:ℝ) < (B.slice d).card)).mp h
  exact ⟨(div_le_iff₀ (by positivity)).mp ((le_add_of_nonneg_right
    (sum_nonneg fun i _ => B.load_nonneg _ i)).trans he),
    (le_add_of_nonneg_left (by positivity)).trans he⟩

lemma target_size (h : B.score d ≤ c) :
    (((B.slice d).image B.D).card:ℝ) ≤ c * B.scale s.P.D := by
  have hn := B.slice_pos d
  apply (div_le_iff₀ (B.scale_pos _)).mp
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (B.slice d).card)
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum ?_) (B.expenses d h).2
  intro i hi
  unfold load
  rw [B.same_slice d hi]
  exact le_add_of_nonneg_right (div_nonneg (by positivity) (B.scale_pos _).le)

omit [Fact p.Prime] in
lemma fibre_le (r : B.Keep d) (i : Fin (B.slice d).card) :
    (B.cell d r).originalFibre (B.Y d) i ≤
      ((B.slice d).filter fun j => B.X j = B.X (B.enum d i)).card := by
  refine card_le_card_of_injOn (fun j => (B.enum d j).val) ?_
    (Subtype.val_injective.comp (B.enum d).injective).injOn
  intro j hj
  simp only [mem_coe, mem_filter] at hj ⊢
  exact ⟨(B.enum d j).property, Encodable.encode_injective hj.2⟩

lemma original_pos (k : Cell) (Y : Fin k.N → ℕ) (i : Fin k.N) :
    0 < k.originalFibre Y i := card_pos.mpr ⟨i, by simp⟩

lemma exceptional_size (h : B.score d ≤ c) (r : B.Keep d) (a : ℝ) :
    let E := (B.cell d r).originalBad (B.Y d) a
    (E.card:ℝ) * exp (B.n * a * log 2) ≤ c * (B.slice d).card * B.scale (s.P.J-s.P.M) := by
  intro E
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (B.expenses d h).2 (B.scale_pos _).le)
  rw [sum_mul]
  apply sum_le_sum_of_injOn (fun j => (B.enum d j).val)
    (Subtype.val_injective.comp (B.enum d).injective).injOn
  · exact image_subset_iff.mpr fun i _ => (B.enum d i).property
  · intro i hi
    have hn : (0:ℝ) < B.n := by exact_mod_cast B.hn
    have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
    have hf : 0 < (B.cell d r).originalFibre (B.Y d) i :=
      original_pos _ _ _
    have ha : a < log₂ ((B.cell d r).originalFibre (B.Y d) i) / B.n :=
      (mem_filter.mp hi).2
    have hu := (lt_div_iff₀ h₂).mp ((lt_div_iff₀ hn).mp ha)
    rw [mul_comm a] at hu
    refine ((exp_lt_exp.mpr hu).le.trans ?_)
    rw [exp_log (by positivity)]
    refine le_trans (Nat.cast_le.mpr (B.fibre_le d r i)) ?_
    apply (div_le_iff₀ (B.scale_pos _)).mp
    unfold load
    rw [B.same_slice d (B.enum d i).property]
    exact le_add_of_nonneg_left (div_nonneg (by positivity) (B.scale_pos _).le)
  · exact fun i _ _ => mul_nonneg (B.load_nonneg _ i) (B.scale_pos _).le

lemma scale_log (u b η : ℝ) (hc : 1 ≤ c)
    (hl : b - η/4 ≤ B.length) (he : log c + log 2 ≤ B.n * (η/4) * log 2) :
    log (c * B.scale u) ≤ B.n * (max (u-b) 0 + η/2) * log 2 := by
  have hn : (0:ℝ) < B.n := by exact_mod_cast B.hn
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hq := B.Q_pos
  have hl' := (le_div_iff₀ h₂).mp ((le_div_iff₀ hn).mp hl)
  let v := B.n * (max (u-b) 0 + η/4) * log 2
  have hv : B.n * u * log 2 - log B.Q ≤ v := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left (u-b) 0) hn.le) h₂.le
    unfold v
    linarith
  have hp : 0 ≤ v := by
    unfold v
    have hm := mul_nonneg (mul_nonneg hn.le (le_max_right (u-b) 0)) h₂.le
    linarith [log_nonneg hc]
  have hs : B.scale u ≤ 2 * exp v := by
    unfold scale
    rw [two_mul, ← div_eq_mul_inv]
    refine add_le_add (one_le_exp_iff.mpr hp) ?_
    simpa only [exp_sub, exp_log hq] using exp_le_exp.mpr hv
  rw [log_mul (by linarith : c ≠ 0) (B.scale_pos _).ne']
  have ht := log_le_log (B.scale_pos u) hs
  rw [log_mul (by norm_num) (exp_pos v).ne', log_exp] at ht
  unfold v at ht
  linarith

/-- Finite version of all three estimates. Only the first estimate uses
the actual normalized length, as required by OriginalCounts. -/
lemma passes_of_score (b η : ℝ) (hη : 0 < η) (hc : 1 ≤ c) (h : B.score d ≤ c)
    (hl : b - η/4 ≤ B.length)
    (he : Fintype.card Ω * (1 + log B.n) + log c + log 2 ≤ B.n * (η/4) * log 2) :
    B.passes b η d := by
  have hn : (0:ℝ) < B.n := by exact_mod_cast B.hn
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hN : (0:ℝ) < (B.slice d).card := by exact_mod_cast B.slice_pos d
  have hc' : 0 < c := by linarith
  have hlo := log_nonneg (by exact_mod_cast (show 1 ≤ B.n from B.hn) : (1:ℝ) ≤ B.n)
  have hs (u) := B.scale_log (c := c) u b η hc hl (by
    linarith only [he, mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))
      (add_nonneg zero_le_one hlo)])
  have hη' := mul_pos (mul_pos hn hη) h₂
  intro r
  refine ⟨?_, ?_, ?_⟩
  · have he' := log_le_log (by exact_mod_cast B.edge_pos : (0:ℝ) < Fintype.card B.Edge)
      (B.expenses d h).1
    rw [log_mul (by positivity) (pow_ne_zero _ B.Q_pos.ne'), log_mul hc'.ne' hN.ne',
      log_pow, Nat.cast_ofNat] at he'
    change s.P.J - 2*B.length - η ≤ log₂ (B.slice d).card / B.n
    unfold length log₂
    field_simp
    linarith only [he', B.type_lower, he, h₂, hη']
  · have ht : 0 < ((B.slice d).image B.D).card :=
      card_pos.mpr ((card_pos.mp (B.slice_pos d)).image _)
    have ht' := (log_le_log (by exact_mod_cast ht) (B.target_size d h)).trans (hs _)
    change log₂ ((B.slice d).image B.D).card / B.n ≤ _
    apply (div_le_iff₀ hn).mpr
    apply (div_le_iff₀ h₂).mpr
    linarith only [ht', hη']
  · intro E hE
    have hu := B.exceptional_size d h r (max (s.P.J - s.P.M - b) 0 + η)
    have hE' : (0:ℝ) < E.card := by exact_mod_cast hE
    have ht := log_le_log (mul_pos hE' (exp_pos _)) hu
    rw [log_mul hE'.ne' (exp_pos _).ne', log_exp,
      mul_right_comm c, log_mul (mul_pos hc' (B.scale_pos _)).ne' hN.ne'] at ht
    change log₂ E.card / B.n ≤ log₂ (B.slice d).card / B.n - η/4
    unfold log₂
    field_simp
    linarith only [ht, hs (s.P.J-s.P.M), hη']

end C3c.LayerR.R1.Batch
