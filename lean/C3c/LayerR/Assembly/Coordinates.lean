module

public import C3c.LayerR.Assembly.Histogram
public import Mathlib.MeasureTheory.Function.Floor

/-! Unimodular coordinates for each primitive row. Both integrals and
integer fibres use the same inverse change of variables. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 Filter Topology Real MeasureTheory
open scoped Classical

variable {A : Type} [AddCommGroup A] {m : ℕ}

def chart (a : Row) (x y : A) : A × A :=
  match a with
  | .s => (x,y)
  | .t => (y,x)
  | .plus => (x-y,y)
  | .minus => (x+y,y)
  | .target => (x+2 • y,y)

lemma chart_form (a : Row) (x y : A) : a.form (chart a x y) = x := by
  cases a
  · rfl
  · rfl
  · exact sub_add_cancel _ _
  · exact add_sub_cancel_right _ _
  · exact add_sub_cancel_right _ _

lemma chart_other (a : Row) (x y : A) : a.other (chart a x y) = y := by
  cases a <;> rfl

lemma chart_recover (a : Row) (z : A × A) : chart a (a.form z) (a.other z) = z :=
  a.recover (chart_form ..) (chart_other ..)

lemma chart_cont (a : Row) :
    Continuous (fun p : Space m => chart a p.1 p.2) := by
  cases a <;> simp only [chart, two_nsmul] <;> fun_prop

def marginal (a : Row) (f : Space m → ℝ) (x : Axis m) := ∫ y, f (chart a x y)

def meshPt (k : ℕ) (v : Vec m) : Axis m := fun i => (v i : ℝ) / K k

lemma chart_point (k : ℕ) (a : Row) (v w : Vec m) :
    point k (chart a v w) = chart a (meshPt k v) (meshPt k w) := by
  cases a <;> ext <;> simp [chart, point, meshPt, div_eq_inv_mul, mul_add, mul_sub]
  ring

def snap (k : ℕ) (x : Axis m) := meshPt k (tile k x)

lemma snap_error (k : ℕ) (x : Axis m) : dist (snap k x) x ≤ (K k)⁻¹ := by
  have hk := K_pos k
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  change _ ≤ (⌊x i * K k⌋ : ℝ) / K k - x i ∧ (⌊x i * K k⌋ : ℝ) / K k - x i ≤ _
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hk, add_mul, neg_mul, inv_mul_cancel₀ hk.ne']
    linarith [Int.lt_floor_add_one (x i * K k)]
  · exact (sub_nonpos.mpr ((div_le_iff₀ hk).mpr (Int.floor_le _))).trans (by positivity)

lemma snap_lim (x : Axis m) : Tendsto (fun k => snap k x) atTop (𝓝 x) := by
  have h : Tendsto K atTop atTop :=
    tendsto_atTop_mono (fun k => (le_add_of_nonneg_right zero_le_one : (k:ℝ) ≤ K k))
      tendsto_natCast_atTop_atTop
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun k => snap_error k x) (tendsto_inv_atTop_zero.comp h))

lemma snap_meas (k : ℕ) : Measurable (snap (m := m) k) := by
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun x : Axis m => x i) := measurable_pi_apply _
  exact ((measurable_of_countable (f := fun z : ℤ => (z : ℝ))).comp
    (h.mul_const (K k)).floor).div_const _

lemma joint_hist (g : Cutoff m) (k : ℕ) :
    entropy (fun z : Space m => g.f (snap k z.1,snap k z.2)) =
      (g.grid ⊤ k).H - 2 * log₂ (K k ^ m) := by
  have h := (tiles_bins m k).entropy (g.grid ⊤ k) (g.Z_pos ⊤ k)
  have he (z : Space m) : g.Z ⊤ k * (g.grid ⊤ k).mass (tiles k z) =
      g.f (snap k z.1,snap k z.2) := by
    rw [g.grid_mass, ite_eq_left (AddSubgroup.mem_top _), mul_div_cancel₀ _ (g.Z_pos _ _).ne']
    exact congrArg g.f (chart_point k .s _ _)
  simp_rw [he, log₂, log_pow] at h
  unfold log₂
  push_cast at h
  rw [h,log_pow]
  ring

local instance (priority := high) : DecidableEq (Vec m) := fun _ _ => Classical.propDecidable _

lemma marginal_hist (g : Cutoff m) (a : Row) (k : ℕ) :
    entropy (fun x : Axis m => ∫ y, g.f (chart a (snap k x) (snap k y))) =
      ((g.grid ⊤ k).map a.form).H - log₂ (K k ^ m) := by
  let p := g.grid ⊤ k
  have h := tile_bins m k
  have hz := g.Z_pos ⊤ k
  have hk := h.pos
  let c := (K k ^ m)⁻¹ * g.Z ⊤ k
  have he (x : Axis m) : (∫ y, g.f (chart a (snap k x) (snap k y))) =
      c * (p.map a.form).mass (tile k x) := by
    let v := tile k x
    let B := p.supp.filter (fun z => a.form z = v)
    have he' (w : Vec m) : g.f (chart a (snap k x) (meshPt k w)) =
        g.Z ⊤ k * p.mass (chart a v w) := by
      rw [show p = _ from rfl, g.grid_mass, ite_eq_left (AddSubgroup.mem_top _),
        mul_div_cancel₀ _ hz.ne', chart_point]
      rfl
    have hm (z : Pair m) (hz : z ∈ B) : chart a v (a.other z) = z := by
      rw [← (Finset.mem_filter.mp hz).2, chart_recover]
    have hi : Set.InjOn a.other B := fun z hz w hw e =>
      (hm z hz).symm.trans ((congrArg (chart a v) e).trans (hm w hw))
    change (∫ y : Axis m, g.f (chart a (snap k x) (meshPt k (tile k y)))) = _
    simp_rw [he']
    rw [h.sum (B.image a.other) (fun w => g.Z ⊤ k * p.mass (chart a v w)),
      Finset.sum_image hi, p.map_mass (Finset.Subset.refl _)]
    · rw [← Finset.mul_sum, ← mul_assoc]
      exact congrArg (c * ·) (Finset.sum_congr rfl (fun z hz => congrArg p.mass (hm z hz)))
    · intro w hw
      have hz' : chart a v w ∉ p.supp := fun hs => hw <| Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨hs,chart_form ..⟩,chart_other ..⟩
      rw [le_antisymm (not_lt.mp (mt Sample.mem.mpr hz')) (p.law.mass_nonneg _ _), mul_zero]
  simp_rw [he]
  exact h.entropy _ (show 0 < c by unfold c; positivity)

end C3c.LayerR.Assembly
