module

public import C3c.LayerR.Assembly.Mesh
public import C3c.LayerR.Assembly.Square

/-! Removal of the compact cutoff. We use the square root of a Gaussian
as an integrable majorant for the entropy integrand near zero. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 R3 Filter Topology Real MeasureTheory Matrix
open scoped Classical

variable {m : ℕ}

def standard (m : ℕ) := entropy (normal (1 : Matrix (Fin m) (Fin m) ℝ))

lemma inv_entropy {ι : Type} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hc : C.PosDef) :
    entropy (normal C⁻¹) = entropy (normal (1 : Matrix ι ι ℝ)) + log₂ C.det / 2 := by
  rw [normal_entropy hc.inv, det_nonsing_inv, Ring.inverse_eq_inv]
  simp only [log₂, log_inv]
  ring

lemma pack_eq :
    (pack (m := m)) = ⇑(MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Fin m ⊕ Fin m => ℝ)).symm := by
  funext z i
  cases i <;> rfl

lemma pack_integral (f : (Fin m ⊕ Fin m → ℝ) → ℝ) :
    (∫ z, f (pack z)) = ∫ x, f x := by
  rw [pack_eq]
  exact (volume_measurePreserving_sumPiEquivProdPi_symm _).integral_comp' f

lemma pack_entropy (f : (Fin m ⊕ Fin m → ℝ) → ℝ) :
    entropy (fun z => f (pack z)) = entropy f := by
  rw [entropy, pack_integral (fun x => term (f x)), pack_integral f]
  rfl

lemma standard_joint (m : ℕ) :
    entropy (normal (1 : Covariance m)) = 2 * standard m := by
  let g := normal (1 : Matrix (Fin m) (Fin m) ℝ)
  have hp : 0 < ∫ x, g x := normal_mass PosDef.one
  have hi : Integrable g := .of_integral_ne_zero hp.ne'
  have ht : Integrable (fun x => term (g x)) := normal_term PosDef.one
  have he (z : Space m) : normal 1 (pack z) = g z.1 * g z.2 := by
    simp only [normal, g, one_mulVec, dotProduct, Fintype.sum_sum_type, pack,
      Sum.elim_inl, Sum.elim_inr, ← exp_add]
    congr 1
    ring
  rw [← pack_entropy]
  simp_rw [he, entropy, term_mul]
  rw [Measure.volume_eq_prod, integral_add (hi.mul_prod ht) (ht.mul_prod hi),
    integral_prod_mul g (fun x => term (g x)), integral_prod_mul (fun x => term (g x)) g,
    integral_prod_mul g g]
  change _ = 2 * entropy g
  rw [entropy, log₂, log₂, log_mul hp.ne' hp.ne']
  field_simp
  ring

lemma joint_gaussian (b : Lift) :
    Tendsto (fun n => entropy (b.f n).f - 2 * standard b.m) atTop
      (𝓝 (log₂ b.C.det / 2)) := by
  have hp : 0 < ∫ z, bell b.C z := by
    change 0 < ∫ z, normal b.C⁻¹ (pack z)
    rw [pack_integral]
    exact normal_mass b.pd.inv
  have hs : Integrable (fun z => √(bell b.C z)) := by
    change Integrable ((fun x => √(normal b.C⁻¹ x)) ∘ pack)
    rw [pack_eq]
    exact (volume_measurePreserving_sumPiEquivProdPi_symm _).integrable_comp_of_integrable
      (normal_sqrt b.pd.inv)
  have ht := entropy_tendsto (fun n => (b.f n).cont.measurable) (fun n => (b.f n).nonneg)
    b.bound (fun z => normal_le b.pd.inv (pack z)) (.of_integral_ne_zero hp.ne') hs b.approx hp
  have he : entropy (bell b.C) = 2 * standard b.m + log₂ b.C.det / 2 := by
    change entropy (fun z => normal b.C⁻¹ (pack z)) = _
    rw [pack_entropy, inv_entropy b.pd, standard_joint]
  simpa only [he,add_sub_cancel_left] using ht.sub_const (2 * standard b.m)

lemma marginal_gaussian (b : Lift) (a : Row) :
    Tendsto (fun n => entropy (marginal a (b.f n).f) - standard b.m) atTop
      (𝓝 (log₂ (formCov b.C (coeff a).1 (coeff a).2).det / 2)) := by
  let D := proj a * b.C * (proj a)ᴴ
  let U := (fibre a)ᴴ * b.C⁻¹ * fibre a
  have hd : D.PosDef := proj_pd b.pd a
  have hu : U.PosDef := fibre_pd b.pd a
  let c := ∫ y, normal U y
  have hc : 0 < c := normal_mass hu
  have hf (x : Axis b.m) : Integrable (fun y => bell b.C (chart a x y)) := by
    obtain ⟨v,hv⟩ := square_completion b.pd a x
    simp_rw [hv]
    exact ((Integrable.of_integral_ne_zero hc.ne').comp_sub_right v).const_mul _
  have he (x : Axis b.m) : marginal a (bell b.C) x = c * normal D⁻¹ x := by
    obtain ⟨v,hv⟩ := square_completion b.pd a x
    simp_rw [marginal,hv]
    rw [integral_const_mul,integral_sub_right_eq_self,mul_comm]
  let u := fun n => marginal a (b.f n).f
  have hm (n) : Measurable (u n) := by
    have h : StronglyMeasurable (Function.uncurry (fun x y => (b.f n).f (chart a x y))) :=
      (rechart (b.f n) a).cont.stronglyMeasurable
    exact h.integral_prod_right.measurable
  have hn (n x) : 0 ≤ u n x := integral_nonneg fun _ => (b.f n).nonneg _
  have hb (n x) : u n x ≤ c * normal D⁻¹ x := by
    rw [← he]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => (b.f n).nonneg _) (hf x)
      (ae_of_all _ fun _ => b.bound n _)
  have ht (x) : Tendsto (fun n => u n x) atTop (𝓝 (c * normal D⁻¹ x)) := by
    rw [← he]
    refine tendsto_integral_of_dominated_convergence _ ?_ (hf x) ?_
      (ae_of_all _ fun _ => b.approx _)
    · intro n
      exact ((rechart (b.f n) a).cont.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact fun n => ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg ((b.f n).nonneg _)]; exact b.bound n _
  have hs : Integrable (fun x => √(c * normal D⁻¹ x)) := by
    simp_rw [sqrt_mul hc.le]
    exact (normal_sqrt hd.inv).const_mul _
  have hp : 0 < ∫ x, c * normal D⁻¹ x := by
    rw [integral_const_mul]
    exact mul_pos hc (normal_mass hd.inv)
  have ht' := entropy_tendsto hm hn hb (fun x =>
    mul_le_of_le_one_right hc.le (normal_le hd.inv x)) (.of_integral_ne_zero hp.ne') hs ht hp
  rw [entropy_const_mul hc (normal_mass hd.inv) (normal_term hd.inv), inv_entropy hd] at ht'
  have hd' : D = formCov b.C (coeff a).1 (coeff a).2 := proj_cov a b.C
  rw [← hd']
  simpa only [standard,add_sub_cancel_left] using ht'.sub_const (standard b.m)

lemma cutoff_limit (b : Lift) :
    Differences (fun n => analytic (b.f n).f) (fun _ => shift (standard b.m))
      (vectorGaussian b.C) :=
  ⟨marginal_gaussian b .s, marginal_gaussian b .t, marginal_gaussian b .plus,
    marginal_gaussian b .minus, marginal_gaussian b .target, joint_gaussian b⟩

/-- The cutoff fields of Lift can always be filled. A continuous taper on
the last unit annulus equals one on the entire ball of radius n. -/
lemma exists_cutoffs (C : Covariance m) :
    ∃ f : ℕ → Cutoff m, (∀ n z, (f n).f z ≤ bell C z) ∧
      ∀ z, Tendsto (fun n => (f n).f z) atTop (𝓝 (bell C z)) := by
  have hc : Continuous (bell C) := by
    change Continuous ((normal C⁻¹) ∘ pack)
    apply (normal_cont _).comp
    apply continuous_pi
    intro i
    cases i
    · rename_i j
      change Continuous (fun z : Space m => z.1 j)
      fun_prop
    · rename_i j
      change Continuous (fun z : Space m => z.2 j)
      fun_prop
  let w (n : ℕ) (z : Space m) := max 0 (min 1 ((n:ℝ)+1-‖z‖))
  have hs (n) : HasCompactSupport (fun z => w n z * bell C z) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space m) ((n:ℝ)+1))
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! he
    have hw : w n z = 0 := max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr he.le))
    exact hz (by simp only [hw, zero_mul])
  let f (n : ℕ) : Cutoff m := {
    f := fun z => w n z * bell C z
    cont := (show Continuous (w n) by unfold w; fun_prop).mul hc
    compact := hs n
    nonneg := fun z => mul_nonneg (le_max_left ..) (exp_pos _).le
    centre := by
      have hw : w n 0 = 1 := by simp [w]
      rw [hw,one_mul]
      exact exp_pos _ }
  refine ⟨f,fun n z => mul_le_of_le_one_left (exp_pos _).le
    (max_le zero_le_one (min_le_left ..)),fun z => ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖z‖)] with n hn
  have hw : w n z = 1 := by
    unfold w
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  change bell C z = w n z * bell C z
  rw [hw, one_mul]

end C3c.LayerR.Assembly
