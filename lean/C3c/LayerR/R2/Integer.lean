module

public import C3c.LayerR.R2.Continuity

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Normed.Group.Bounded

/-! Exact samples of a fixed continuous cutoff on Λ/K, K = k + 1. -/

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology Real
open scoped Classical

variable {X Y W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]


abbrev Vec (m : ℕ) := Fin m → ℤ
abbrev Pair (m : ℕ) := Vec m × Vec m
abbrev Space (m : ℕ) := (Fin m → ℝ) × (Fin m → ℝ)

variable {m : ℕ}

def cube (m n : ℕ) : Finset (Vec m) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) (n : ℤ)

lemma cube_card (m n : ℕ) : (cube m n).card = (2*n+1)^m := by
  rw [cube, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

lemma cube_mem {n : ℕ} {x : Vec m} : x ∈ cube m n ↔ ‖x‖ ≤ (n : ℝ) := by
  rw [cube, Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (by positivity)]
  apply forall_congr'
  intro j
  rw [Finset.mem_Icc, Int.norm_eq_abs, abs_le]
  norm_cast

def square (m n : ℕ) := cube m n ×ˢ cube m n

lemma square_mem {n : ℕ} {x : Pair m} : x ∈ square m n ↔ ‖x‖ ≤ (n : ℝ) := by
  rw [square, Finset.mem_product, cube_mem, cube_mem, Prod.norm_def, max_le_iff]

def K (k : ℕ) : ℝ := (k:ℝ) + 1
lemma K_pos (k : ℕ) : 0 < K k := by unfold K; positivity

def point (k : ℕ) (x : Pair m) : Space m :=
  (K k)⁻¹ • ((fun j => (x.1 j : ℝ)), (fun j => (x.2 j : ℝ)))

lemma point_norm (k : ℕ) (x : Pair m) : ‖point k x‖ = ‖x‖ / K k := by
  have h (v : Vec m) : ‖fun j => (v j : ℝ)‖ = ‖v‖ := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      exact fun i => (Int.norm_cast_real _).le.trans (norm_le_pi_norm v i)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      exact fun i => (Int.norm_cast_real _).symm.le.trans (norm_le_pi_norm (fun j => (v j : ℝ)) i)
  rw [point, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (K_pos k)).le,
    Prod.norm_def, h, h, Prod.norm_def, div_eq_inv_mul]

lemma point_add (k : ℕ) (x z : Pair m) : point k (x+z) = point k x + point k z := by
  unfold point
  rw [← smul_add]
  congr 1
  ext <;> simp

/-- Cutoffs of nonsingular Gaussian densities can be taken positive at the centre.
No choice of normalization of f is needed. -/
structure Cutoff (m : ℕ) where
  f : Space m → ℝ
  cont : Continuous f
  compact : HasCompactSupport f
  nonneg : ∀ y, 0 ≤ f y
  centre : 0 < f 0

namespace Cutoff

variable (g : Cutoff m)

lemma radius : ∃ r : ℕ, ∀ k (x : Pair m), 0 < g.f (point k x) → ‖x‖ ≤ r * K k := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp g.compact.isCompact.isBounded
  obtain ⟨r,hr⟩ := exists_nat_gt R
  refine ⟨r, fun k x hx => ?_⟩
  have hb := hR (point k x) (subset_tsupport _ hx.ne')
  rw [point_norm] at hb
  exact (div_le_iff₀ (K_pos k)).mp (hb.trans hr.le)

def atoms (Λ : AddSubgroup (Pair m)) (k : ℕ) :=
  (square m (g.radius.choose * (k+1))).filter fun x => x ∈ Λ ∧ 0 < g.f (point k x)

lemma mem_atoms {Λ : AddSubgroup (Pair m)} {k : ℕ} {x : Pair m} :
    x ∈ g.atoms Λ k ↔ x ∈ Λ ∧ 0 < g.f (point k x) := by
  rw [atoms, Finset.mem_filter]
  exact and_iff_right_of_imp fun h => square_mem.mpr (by
    push_cast
    exact g.radius.choose_spec k x h.2)

def Z (Λ : AddSubgroup (Pair m)) (k : ℕ) :=
  ∑ x ∈ g.atoms Λ k, g.f (point k x)

lemma Z_pos (Λ : AddSubgroup (Pair m)) (k : ℕ) : 0 < g.Z Λ k := by
  have hz : point k (0 : Pair m) = 0 := norm_eq_zero.mp (by simp [point_norm])
  refine Finset.sum_pos (fun x hx => (g.mem_atoms.mp hx).2)
    ⟨0,g.mem_atoms.mpr ⟨Λ.zero_mem,?_⟩⟩
  rw [hz]
  exact g.centre

def grid (Λ : AddSubgroup (Pair m)) (k : ℕ) : Sample (Pair m) where
  I := ↥(g.atoms Λ k)
  law := {
    p := fun x => g.f (point k x.val) / g.Z Λ k
    pos := fun x => div_pos (g.mem_atoms.mp x.property).2 (g.Z_pos Λ k)
    total := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      change (∑ i ∈ (g.atoms Λ k).attach, g.f (point k i.val)) * (g.Z Λ k)⁻¹ = 1
      rw [Finset.sum_attach (g.atoms Λ k) (fun x => g.f (point k x))]
      exact mul_inv_cancel₀ (g.Z_pos Λ k).ne' }
  val := Subtype.val

lemma grid_mass (Λ : AddSubgroup (Pair m)) (k : ℕ) (x : Pair m) :
    (g.grid Λ k).mass x = if x ∈ Λ then g.f (point k x) / g.Z Λ k else 0 := by
  by_cases h : x ∈ g.atoms Λ k
  · rw [ite_eq_left (g.mem_atoms.mp h).1]
    simp only [Sample.mass, Law.mass, grid]
    rw [Finset.sum_eq_single (⟨x,h⟩ : ↥(g.atoms Λ k))]
    · exact ite_eq_left rfl
    · exact fun y _ hy => ite_eq_right fun e => hy (Subtype.ext e)
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  · have hz : (g.grid Λ k).mass x = 0 := by
      simp only [Sample.mass, Law.mass, grid]
      apply Finset.sum_eq_zero
      intro y _
      apply ite_eq_right
      intro e
      exact h (e ▸ y.property)
    rw [hz]
    split
    · rename_i hx
      have he : g.f (point k x) = 0 := le_antisymm (not_lt.mp fun e =>
        h (g.mem_atoms.mpr ⟨hx,e⟩)) (g.nonneg _)
      rw [he,zero_div]
    · rfl

/-- A small cube about the centre already contributes a constant multiple
of the number of mesh points per unit volume. -/
lemma lower : ∃ c : ℝ, 0 < c ∧ ∀ k, c * K k ^ (2*m) ≤ g.Z ⊤ k := by
  let b := g.f 0 / 2
  have hb : 0 < b := half_pos g.centre
  obtain ⟨δ, hd, hh⟩ := Metric.mem_nhds_iff.mp
    (g.cont.continuousAt (lt_mem_nhds (half_lt_self g.centre)))
  let d := δ / 2
  have hd' : 0 < d := half_pos hd
  refine ⟨b * d ^ (2*m), by positivity, fun k => ?_⟩
  let n := ⌊d * K k⌋₊
  have hk := K_pos k
  have hs (x : Pair m) (hx : x ∈ square m n) : b < g.f (point k x) := by
    apply hh
    rw [Metric.mem_ball, dist_zero_right, point_norm]
    exact ((div_le_iff₀ hk).mpr ((square_mem.mp hx).trans
      (Nat.floor_le (by positivity : 0 ≤ d * K k)))).trans_lt (half_lt_self hd)
  have hsub : square m n ⊆ g.atoms ⊤ k :=
    fun x hx => g.mem_atoms.mpr ⟨AddSubgroup.mem_top _, hb.trans (hs x hx)⟩
  have hn : d * K k ≤ (2*n+1 : ℕ) := by
    push_cast
    have h : d * K k < (n:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ = b * (d * K k) ^ (2*m) := by rw [mul_pow, mul_assoc]
    _ ≤ b * ((2*n+1 : ℕ) : ℝ) ^ (2*m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) hb.le
    _ = ∑ _x ∈ square m n, b := by
      rw [Finset.sum_const, nsmul_eq_mul, square, Finset.card_product, cube_card,
        ← pow_add, two_mul m, Nat.cast_pow, mul_comm]
    _ ≤ ∑ x ∈ square m n, g.f (point k x) := Finset.sum_le_sum fun x hx => (hs x hx).le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => g.nonneg _

lemma mesh (Λ : AddSubgroup (Pair m)) :
    Mesh Λ (g.grid ⊤) (g.grid Λ) (fun k => K k ^ (2*m)) := by
  obtain ⟨c,hc,hl⟩ := g.lower
  have bound (k : ℕ) : K k ^ (2*m) / g.Z ⊤ k ≤ 1/c := by
    rw [div_le_div_iff₀ (g.Z_pos _ _) hc, one_mul, mul_comm]
    exact hl k
  have ht (k x) : K k ^ (2*m) * (g.grid ⊤ k).mass x =
      K k ^ (2*m) / g.Z ⊤ k * g.f (point k x) := by
    rw [grid_mass, ite_eq_left (AddSubgroup.mem_top x)]
    ring
  constructor
  · exact Eventually.of_forall fun k => pow_pos (K_pos k) _
  · obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (g.compact.isCompact_range g.cont).isBounded
    refine ⟨1/c*C, Eventually.of_forall fun k x => ?_⟩
    rw [ht]
    exact mul_le_mul (bound k) ((le_abs_self _).trans (hC _ ⟨_,rfl⟩)) (g.nonneg _) (by positivity)
  · intro z ε he
    obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
      (g.compact.uniformContinuous_of_continuous g.cont) (c*ε) (by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (‖z‖ / δ))]
      with k hk
    intro x
    have hx : dist (point k (x+z)) (point k x) < δ := by
      rw [point_add, dist_eq_norm, add_sub_cancel_left, point_norm,
        div_lt_iff₀ (K_pos k), mul_comm, ← div_lt_iff₀ hd]
      exact hk.trans (lt_add_one _)
    have hf := hu hx
    rw [Real.dist_eq] at hf
    rw [ht, ht, ← mul_sub, abs_mul, abs_of_pos (div_pos (pow_pos (K_pos k) _) (g.Z_pos _ _))]
    exact (mul_le_mul (bound k) hf.le (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  · refine Eventually.of_forall fun k => ⟨g.Z Λ k / g.Z ⊤ k,
      div_pos (g.Z_pos _ _) (g.Z_pos _ _), fun x => ?_⟩
    rw [grid_mass, grid_mass, ite_eq_left (AddSubgroup.mem_top x)]
    split
    · have h := g.Z_pos Λ k
      field_simp
    · rw [mul_zero]
