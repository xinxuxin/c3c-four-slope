module

public import C3c.LayerR.Assembly.Coordinates

/-! Ordinary-grid entropy convergence at fixed compact cutoff. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 Filter Topology Real MeasureTheory
open scoped Classical

variable {m : ℕ}

def rechart (g : Cutoff m) (a : Row) : Cutoff m where
  f z := g.f (chart a z.1 z.2)
  cont := g.cont.comp (chart_cont a)
  compact := by
    let u := fun z : Space m => (a.form z,a.other z)
    have hc : Continuous u := by
      cases a
      · exact continuous_id
      · exact continuous_snd.prodMk continuous_fst
      · exact (continuous_fst.add continuous_snd).prodMk continuous_snd
      · exact (continuous_fst.sub continuous_snd).prodMk continuous_snd
      · change Continuous (fun z : Space m => (z.1 - 2 • z.2, z.2))
        simp only [two_nsmul]
        fun_prop
    apply HasCompactSupport.of_support_subset_isCompact (g.compact.isCompact.image hc)
    intro z hz
    exact ⟨_, subset_tsupport g.f hz, Prod.ext (chart_form ..) (chart_other ..)⟩
  nonneg _ := g.nonneg _
  centre := by
    have he : chart a (0 : Axis m) 0 = 0 := by cases a <;> simp [chart]
    exact he.symm ▸ g.centre

def raw (g : Cutoff m) (k : ℕ) (z : Space m) := g.f (snap k z.1,snap k z.2)

lemma raw_meas (g : Cutoff m) (k : ℕ) : Measurable (raw g k) :=
  g.cont.measurable.comp (((snap_meas k).comp measurable_fst).prodMk
    ((snap_meas k).comp measurable_snd))

lemma raw_lim (g : Cutoff m) (z : Space m) :
    Tendsto (fun k => raw g k z) atTop (𝓝 (g.f z)) :=
  (g.cont.tendsto z).comp ((snap_lim z.1).prodMk_nhds (snap_lim z.2))

lemma raw_box (g : Cutoff m) :
    ∃ R C : ℝ, 0 ≤ C ∧ ∀ k z, raw g k z ≤ C ∧ (0 < raw g k z → ‖z‖ ≤ R) := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp g.compact.isCompact.isBounded
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (g.compact.isCompact_range g.cont).isBounded
  refine ⟨R+1,C,(norm_nonneg _).trans (hC _ ⟨0,rfl⟩),fun k z =>
    ⟨(le_abs_self _).trans (hC _ ⟨_,rfl⟩),fun hz => ?_⟩⟩
  let w := (snap k z.1,snap k z.2)
  have hw : ‖w‖ ≤ R := hR w (subset_tsupport g.f hz.ne')
  have hd : dist w z ≤ 1 :=
    (max_le (snap_error k z.1) (snap_error k z.2)).trans
      (inv_le_one_of_one_le₀ (by unfold K; simp))
  rw [dist_eq_norm] at hd
  have hh := norm_sub_le w (w-z)
  rw [sub_sub_cancel] at hh
  exact hh.trans (add_le_add hw hd)

variable {E : Type} [NormedAddCommGroup E] [ProperSpace E] [MeasureSpace E]
    [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]

def envelope (R C : ℝ) (x : E) := (Metric.closedBall (0 : E) R).indicator (fun _ => C) x

lemma env_int (R C : ℝ) : Integrable (envelope (E := E) R C) :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)

lemma env_bound {D : Type} [NormedAddCommGroup D] {R C v : ℝ} (x : D) (h : v ≤ C) (hs : 0 < v → ‖x‖ ≤ R) :
    v ≤ envelope R C x := by
  simp only [envelope, Set.indicator_apply, Metric.mem_closedBall, dist_zero_right]
  split
  · exact h
  · exact not_lt.mp (mt hs ‹_›)

lemma box_limit {R C : ℝ} {u : ℕ → E → ℝ} {f : E → ℝ}
    (hu : ∀ n, Measurable (u n)) (hn : ∀ n z, 0 ≤ u n z)
    (hc : 0 ≤ C) (hb : ∀ n z, u n z ≤ C ∧ (0 < u n z → ‖z‖ ≤ R))
    (ht : ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (f z))) (hp : 0 < ∫ z, f z) :
    Tendsto (fun n => entropy (u n)) atTop (𝓝 (entropy f)) := by
  apply entropy_tendsto hu hn (fun n z => env_bound z (hb n z).1 (hb n z).2)
    (C := C) _ (env_int R C) _ ht hp
  · intro z
    simp only [envelope,Set.indicator_apply]
    split <;> first | exact hc | exact le_rfl
  · convert env_int (E := E) R (√C) using 1
    funext z
    simp only [envelope,Set.indicator_apply]
    split <;> simp

lemma raw_joint (g : Cutoff m) :
    Tendsto (fun k => entropy (raw g k)) atTop (𝓝 (entropy g.f)) := by
  obtain ⟨R,C,hc,hb⟩ := raw_box g
  exact box_limit (raw_meas g) (fun _ _ => g.nonneg _) hc hb (raw_lim g)
    (g.cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero g.compact g.nonneg g.centre.ne')

lemma raw_marginal (g : Cutoff m) :
    Tendsto (fun k => entropy (fun x => ∫ y, raw g k (x,y))) atTop
      (𝓝 (entropy (fun x => ∫ y, g.f (x,y)))) := by
  obtain ⟨R,C,hc,hb⟩ := raw_box g
  let p := fun k (x : Axis m) (y : Axis m) => raw g k (x,y)
  have hm (k) : StronglyMeasurable (Function.uncurry (p k)) := (raw_meas g k).stronglyMeasurable
  have hn (k x y) : 0 ≤ p k x y := g.nonneg _
  let v := envelope (E := Axis m) R C
  have hv : Integrable v := env_int R C
  have bound (k x y) : p k x y ≤ v y :=
    env_bound y (hb k (x,y)).1 fun h => (max_le_iff.mp ((hb k (x,y)).2 h)).2
  have hc' : 0 ≤ ∫ y, v y := integral_nonneg fun y => (hn 0 0 y).trans (bound 0 0 y)
  refine box_limit (R := R) (fun k => (hm k).integral_prod_right.measurable)
    (fun k x => integral_nonneg (hn k x)) hc' (fun k x => ⟨?_,?_⟩) (fun x => ?_) ?_
  · exact integral_mono_of_nonneg (ae_of_all _ (hn k x)) hv (ae_of_all _ (bound k x))
  · contrapose!
    intro hx
    have he (y) : p k x y = 0 := le_antisymm (not_lt.mp fun h =>
      (not_le.mpr hx) (max_le_iff.mp ((hb k (x,y)).2 h)).1) (hn k x y)
    change (∫ y, p k x y) ≤ 0
    simp [he]
  · apply tendsto_integral_of_dominated_convergence v _ hv
    · exact fun k => ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (hn k x y)]; exact bound k x y
    · exact ae_of_all _ fun y => raw_lim g (x,y)
    · exact fun k => ((raw_meas g k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · rw [← integral_prod _ (g.cont.integrable_of_hasCompactSupport g.compact)]
    exact g.cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero g.compact g.nonneg g.centre.ne'

def analytic (f : Space m → ℝ) : Profile :=
  let H := fun a => entropy (marginal a f)
  ⟨H .s,H .t,H .plus,H .minus,H .target,entropy f⟩

lemma full_grid (g : Cutoff m) :
    Differences (fun k => entries (g.grid ⊤ k))
      (shift ∘ fun k => log₂ (K k ^ m)) (analytic g.f) := by
  have hr (a : Row) : Tendsto (fun k => ((g.grid ⊤ k).map a.form).H - log₂ (K k ^ m))
      atTop (𝓝 (entropy (marginal a g.f))) := by
    simp_rw [← marginal_hist]
    exact raw_marginal (rechart g a)
  have hj : Tendsto (fun k => (g.grid ⊤ k).H - 2*log₂ (K k ^ m)) atTop (𝓝 (entropy g.f)) := by
    simp_rw [← joint_hist]
    exact raw_joint g
  exact ⟨hr .s,hr .t,hr .plus,hr .minus,hr .target,hj⟩

end C3c.LayerR.Assembly
