module

public import C3c.Classes.Limits
public import C3c.LayerR.R3.IID
public import C3c.LayerR.R3.Reduction

/-! K9. Arbitrary nonsingular Gaussian pairs in the coordinates of D2.
As in D7 the common differential entropy translation has been removed. -/

@[expose] public section

noncomputable section
namespace C3c.LayerR.R3
open C3c.Classes Matrix

variable {m : ℕ}

def addProfile (P Q : Profile) : Profile :=
  ⟨P.s + Q.s, P.t + Q.t, P.plus + Q.plus, P.minus + Q.minus, P.D + Q.D, P.J + Q.J⟩

def vectorLift (P : Profile) (C : Covariance m) := addProfile P (vectorGaussian C)

/-- Exact agreement with the i.i.d. D7 lift in all six entries. -/
theorem iid_lift (P : Profile) (m : ℕ) (u v : ℝ) :
    vectorLift P (iidCov m u v) = lift P m u v := by
  rw [vectorLift, iid_profile]
  rfl

variable {w : Weights} {C : Covariance m}

/-- A single point in the open disk dominates the average functional. -/
theorem gaussian_reduction (hw : w.admissible) (_hm : 1 ≤ m) (hC : C.PosDef) :
    ∃ u v : ℝ, u^2 + v^2 < 1 ∧ w.L (vectorGaussian C) ≤ m * w.L (gaussian u v) := by
  obtain ⟨S,T,h,hp⟩ := covariance_profile hC
  rw [hp]
  exact gram_reduction hw S T h

theorem gaussian_lt (hw : w.admissible) (hm : 1 ≤ m) (hC : C.PosDef) {K : ℝ}
    (hG : ∀ {u v : ℝ}, u^2 + v^2 < 1 → w.L (gaussian u v) < -K) :
    w.L (vectorGaussian C) < -(K*m) := by
  obtain ⟨u,v,hd,h⟩ := gaussian_reduction hw hm hC
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  exact h.trans_lt ((mul_lt_mul_of_pos_left (hG hd) hp).trans_eq (by ring))

theorem L_add (w : Weights) (P Q : Profile) :
    w.L (addProfile P Q) = w.L P + w.L Q := by
  simp only [Weights.L, addProfile]
  ring

theorem lift_negative (hw : w.admissible) (hm : 1 ≤ m) (hC : C.PosDef) {P : Profile}
    {K : ℝ} (hR : w.L P ≤ K*m)
    (hG : ∀ {u v : ℝ}, u^2 + v^2 < 1 → w.L (gaussian u v) < -K) :
    w.L (vectorLift P C) < 0 := by
  rw [vectorLift, L_add]
  linarith only [hR, gaussian_lt hw hm hC hG]

theorem limit_of_negative (hw : w.admissible) {P : Profile} {r : ℝ}
    (hl : w.L P < 0) (h : LimitingRate P r) : r ≤ (1+2*w.r)/(1+w.r) := by
  obtain ⟨hr,ha,hb,hc,hd,hs⟩ := hw
  have hpos : 0 < 1+w.r := by positivity
  have hs₁ : P.s ≤ P.M := le_max_of_le_left (le_max_left ..)
  have hs₂ : P.t ≤ P.M := le_max_of_le_left (le_max_right ..)
  have hs₃ : P.plus ≤ P.M := le_max_of_le_right (le_max_left ..)
  have hs₄ : P.minus ≤ P.M := le_max_of_le_right (le_max_right ..)
  apply h.le ((le_div_iff₀ hpos).mpr (by linarith only [hr]))
    ((div_le_iff₀ hpos).mpr (by linarith only [hr]))
  field_simp
  unfold Weights.L at hl
  linarith only [hl, mul_le_mul_of_nonneg_left hs₁ ha, mul_le_mul_of_nonneg_left hs₂ hb,
    mul_le_mul_of_nonneg_left hs₃ hc, mul_le_mul_of_nonneg_left hs₄ hd, congrArg (· * P.M) hs]

variable {Ω G : Type} [Fintype Ω] [AddCommGroup G] [Fintype G]
  (μ : Law Ω) (S T : Ω → G) (hm : 1 ≤ m) (hC : C.PosDef) {r : ℝ}

include hm hC

theorem binary_bound (h : Bin μ S T (1/50000) m) :
    let P := vectorLift (profile μ S T) C
    P.D > P.M → 2 * P.M > P.J → P.rate < 1.702978620110 := by
  intro P hD hJ
  have hl := lift_negative binary_weights.1 hm hC (binary_residue μ S T h)
    binary_gaussian
  exact (Weights.compare binary_weights.1 hl hD hJ).trans binary_weights.2

theorem binary_limit (h : Bin μ S T (1/50000) m)
    (hr : LimitingRate (vectorLift (profile μ S T) C) r) : r ≤ 1.702978620110 := by
  have hl := lift_negative binary_weights.1 hm hC (binary_residue μ S T h)
    binary_gaussian
  exact (limit_of_negative binary_weights.1 hl hr).trans binary_weights.2.le

theorem product_bound (h : ProdClass μ S T m) :
    let P := vectorLift (profile μ S T) C
    P.D > P.M → 2 * P.M > P.J → P.rate < 1.727607151844 := by
  intro P hD hJ
  have hl := lift_negative product_weights.1 hm hC (product_residue μ S T h)
    product_gaussian
  exact (Weights.compare product_weights.1 hl hD hJ).trans product_weights.2

theorem product_limit (h : ProdClass μ S T m)
    (hr : LimitingRate (vectorLift (profile μ S T) C) r) : r ≤ 1.727607151844 := by
  have hl := lift_negative product_weights.1 hm hC (product_residue μ S T h)
    product_gaussian
  exact (limit_of_negative product_weights.1 hl hr).trans product_weights.2.le

theorem excess_bound (h : Exc μ S T 2 m) :
    let P := vectorLift (profile μ S T) C
    P.D > P.M → 2 * P.M > P.J → P.rate < 1.734435464403 := by
  intro P hD hJ
  have hl := lift_negative excess_weights.1 hm hC (excess_residue μ S T h)
    excess_gaussian
  exact (Weights.compare excess_weights.1 hl hD hJ).trans_eq excess_weights.2

theorem excess_limit (h : Exc μ S T 2 m)
    (hr : LimitingRate (vectorLift (profile μ S T) C) r) : r ≤ 1.734435464403 := by
  have hl := lift_negative excess_weights.1 hm hC (excess_residue μ S T h)
    excess_gaussian
  exact (limit_of_negative excess_weights.1 hl hr).trans_eq excess_weights.2

end C3c.LayerR.R3
