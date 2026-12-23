module

public import C3c.LayerR.Assembly.Transfer
public import C3c.LayerR.Assembly.Gaussian

/-! Combine the ordinary Gaussian limit, effective residues, and the
finite rectangular blocks at their common supporting weights. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 Filter Topology

def Lift.adjustment (b : Lift) :=
  correction b.L (diagonal b.q) b.μ (digits b.q ∘ b.X) (digits b.q ∘ b.Y)

def Lift.parent (b : Lift) := R3.vectorLift b.adjustment b.C

lemma Lift.realizes (b : Lift) : Realizes b.tables b.parent := by
  let N := fun n => R2.add b.adjustment (analytic (b.f n).f)
  refine ⟨N, fun _ k => log₂ (K k ^ b.m), fun _ => standard b.m, fun n => ?_, ?_⟩
  · exact (lattice_lift (b.f n) b.L b.index b.q b.μ b.X b.Y).1.trans (full_grid (b.f n))
  · have ha : Differences N (fun n => analytic (b.f n).f) b.adjustment := by
      constructor <;> simp only [N,R2.add,add_sub_cancel_right] <;> exact tendsto_const_nhds
    exact ha.trans (cutoff_limit b)

lemma Lift.parent_rate (b : Lift) {r : ℝ} (hr : BroadRate b.tables r)
    (hd : b.parent.M < b.parent.D) (hj : b.parent.J < 2*b.parent.M) : r ≤ b.parent.rate :=
  b.realizes.parent hr hd hj

lemma Lift.costs (b : Lift) :
    let P := profile b.μ b.left b.right
    binary.L b.adjustment ≤ binary.L P ∧ product.L b.adjustment ≤ product.L P ∧
      excess.L b.adjustment ≤ excess.L P :=
  (lattice_lift (b.f 0) b.L b.index b.q b.μ b.X b.Y).2

lemma Lift.binary_negative (b : Lift) (h : b.binaryClass) : binary.L b.parent < 0 := by
  let : Finite (Vec b.m ⧸ (effective b.L).map (diagonal b.q)) := effective_finite b.q b.L b.index
  let := Fintype.ofFinite (Vec b.m ⧸ (effective b.L).map (diagonal b.q))
  exact R3.lift_negative binary_weights.1 b.hm b.pd
    (b.costs.1.trans (binary_residue b.μ b.left b.right h)) binary_gaussian

lemma Lift.excess_negative (b : Lift) (h : b.excessClass) : excess.L b.parent < 0 := by
  let : Finite (Vec b.m ⧸ (effective b.L).map (diagonal b.q)) := effective_finite b.q b.L b.index
  let := Fintype.ofFinite (Vec b.m ⧸ (effective b.L).map (diagonal b.q))
  exact R3.lift_negative excess_weights.1 b.hm b.pd
    (b.costs.2.2.trans (excess_residue b.μ b.left b.right h)) excess_gaussian

def price := (3-product.r)/3 * log₂ 3

lemma Lift.product_cost (b : Lift) {a : ℝ} (h : Blocks b.μ b.left b.right a) :
    product.L b.parent < price * (a - b.m) := by
  have hr := b.costs.2.1.trans (blocks_bound b.μ b.left b.right h
    (effective_finite b.q b.L b.index))
  have hg := R3.gaussian_lt product_weights.1 b.hm b.pd product_gaussian
  rw [Lift.parent, R3.vectorLift, R3.L_add, price, mul_sub]
  linarith only [hr,hg]

lemma ProductFamily.cost {F : Family} {a : ℝ} (h : ProductFamily F a) :
    ∃ P, Realizes F P ∧ product.L P < price * a := by
  induction h with
  | broad b h => exact ⟨_,b.realizes,b.product_cost h⟩
  | @finite Ω _ μ m K q _ X Y k hm he hk h =>
    exact ⟨_,Realizes.fixed _,R4.mixed_cost (R4.Mixed.finite μ q X Y hm he hk h)⟩
  | append _ _ ih jh =>
    obtain ⟨P,hP,hp⟩ := ih
    obtain ⟨Q,hQ,hq⟩ := jh
    refine ⟨_, hP.tensor hQ, ?_⟩
    change product.L (R3.addProfile P Q) < _
    rw [R3.L_add,mul_add]
    exact add_lt_add hp hq

lemma ProductFamily.negative {F : Family} {a : ℝ} (h : ProductFamily F a) (ha : a ≤ 0) :
    ∃ P, Realizes F P ∧ product.L P < 0 := by
  obtain ⟨P,hP,hc⟩ := h.cost
  have hp : 0 ≤ price := by
    have hl : 0 ≤ log₂ 3 := div_nonneg (Real.log_nonneg (by norm_num))
      (Real.log_nonneg (by norm_num))
    exact mul_nonneg (by norm_num [product,row]) hl
  exact ⟨P,hP,hc.trans_le (mul_nonpos_of_nonneg_of_nonpos hp ha)⟩

end C3c.LayerR.Assembly
