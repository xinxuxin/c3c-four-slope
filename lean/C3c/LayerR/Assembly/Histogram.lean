module

public import C3c.LayerR.Assembly.Integral
public import C3c.LayerR.R2.Concrete

/-! A histogram uses cells of volume 1/s. Its entropy is exactly the
finite entropy minus log₂ s. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 Filter Topology Real MeasureTheory
open scoped Classical

variable {E X : Type} [MeasureSpace E] {s : ℝ} {bin : E → X}

structure Bins (bin : E → X) (s : ℝ) : Prop where
  pos : 0 < s
  sets : ∀ i, MeasurableSet {x | bin x = i}
  vol : ∀ i, volume {x | bin x = i} = ENNReal.ofReal s⁻¹

lemma Bins.sum (h : Bins bin s) (B : Finset X) (f : X → ℝ)
    (hz : ∀ i, i ∉ B → f i = 0) :
    (∫ x, f (bin x)) = s⁻¹ * ∑ i ∈ B, f i := by
  have he (x : E) : f (bin x) =
      ∑ i ∈ B, {z | bin z = i}.indicator (fun _ => f i) x := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_ite_eq]
    split
    · rfl
    · exact hz _ ‹_›
  simp_rw [he]
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ (h.sets i), measureReal_def, h.vol,
      ENNReal.toReal_ofReal (inv_nonneg.mpr h.pos.le), smul_eq_mul]
  · intro i _
    exact (integrable_indicator_iff (h.sets i)).mpr (integrableOn_const (by
      rw [h.vol]; exact ENNReal.ofReal_ne_top))

lemma Bins.entropy (h : Bins bin s) (p : Sample X) {a : ℝ} (ha : 0 < a) :
    entropy (fun x => a * p.mass (bin x)) = p.H - log₂ s := by
  have hz (i : X) (hi : i ∉ p.supp) : p.mass i = 0 :=
    le_antisymm (not_lt.mp (mt Sample.mem.mpr hi)) (p.law.mass_nonneg _ i)
  unfold Assembly.entropy
  rw [h.sum p.supp (fun i => term (a * p.mass i)) (by intro i hi; simp [hz i hi, term]),
    h.sum p.supp (fun i => a * p.mass i) (by intro i hi; simp [hz i hi]),
    p.scaled (Finset.Subset.refl _) ha, ← Finset.mul_sum, p.total (Finset.Subset.refl _),
    mul_one, log₂, log₂, log₂, log_mul (inv_ne_zero h.pos.ne') ha.ne', log_inv]
  have := h.pos
  field_simp
  ring

abbrev Axis (m : ℕ) := Fin m → ℝ
variable {m : ℕ}

def tile (k : ℕ) (x : Axis m) : Vec m := fun i => ⌊x i * K k⌋

lemma tile_bins (m k : ℕ) : Bins (tile (m := m) k) (K k ^ m) := by
  let I (i : ℤ) := Set.Ico ((i:ℝ) / K k) ((i+1:ℝ) / K k)
  have hk := K_pos k
  have he (v : Vec m) : {x | tile k x = v} = Set.univ.pi (fun j => I (v j)) := by
    ext x
    simp [tile, funext_iff, Set.mem_pi, I, Int.floor_eq_iff,
      div_le_iff₀ hk, lt_div_iff₀ hk]
  refine ⟨pow_pos hk _, fun i => ?_, fun i => ?_⟩
  · rw [he]
    exact (measurableSet_pi (Set.countable_univ)).mpr (.inl (fun _ _ => measurableSet_Ico))
  · rw [he, volume_pi_pi]
    have hv (z : ℤ) : volume (I z) = ENNReal.ofReal (K k)⁻¹ := by
      rw [show I z = _ from rfl, volume_Ico]
      congr 1
      ring
    simp only [hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow,
      ENNReal.ofReal_pow (inv_nonneg.mpr hk.le)]

def tiles (k : ℕ) (x : Space m) : Pair m := (tile k x.1, tile k x.2)

lemma tiles_bins (m k : ℕ) : Bins (tiles (m := m) k) ((K k ^ m)^2) := by
  have h := tile_bins m k
  have he (v : Pair m) : {x | tiles k x = v} =
      {x | tile k x = v.1} ×ˢ {x | tile k x = v.2} := by
    ext x
    simp [tiles, Prod.ext_iff]
  refine ⟨pow_pos h.pos _, fun i => ?_, fun i => ?_⟩
  · rw [he]
    exact (h.sets _).prod (h.sets _)
  · rw [he, Measure.volume_eq_prod, Measure.prod_prod, h.vol, h.vol, sq, mul_inv,
      ENNReal.ofReal_mul (inv_nonneg.mpr h.pos.le)]

end C3c.LayerR.Assembly
