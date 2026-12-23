module

public import C3c.LayerR.R4.Carry
public import C3c.LayerR.R4.Decode
public import C3c.LayerR.R4.Diagonals

/-! The finite rectangular part of Theorem 1.3(b)(ii). Entropies are in bits. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.R4
open C3c.Classes C3c.Classes.FiniteNoise

variable {Ω : Type} [Fintype Ω] {m K : ℕ}

variable (μ : Law Ω) (q : Fin m → ℕ) (S T : Ω → Residue q)

variable [hq : ∀ i, NeZero (q i)]

include hq in
theorem rectangular_increments (K : ℕ) :
    Increments (profile μ S T) (rectangular μ q S T K) m K := by
  refine ⟨?_, ?_, joint_H μ q S T K, ?_, ?_, target_H μ q S T K⟩
  · have h : (noise K).H Prod.fst = (binom K).H id := left_H _ _ id
    exact (axis_H μ q S (K := K) Prod.fst).trans (by rw [h]; rfl)
  · have h : (noise K).H Prod.snd = (binom K).H id := right_H _ _ id
    exact (axis_H μ q T (K := K) Prod.snd).trans (by rw [h]; rfl)
  · let R := fun a i => ((S a i).val : ℤ) + (T a i).val
    let f := fun x : Pair K => (x.1.val : ℤ) + x.2.val
    have h := diagonal_H μ q (noise K) (S+T) R (by simp [R]) f
    have he : rowValue q R f = axis q S Prod.fst + axis q T Prod.snd := by
      funext x i
      simp only [rowValue, R, f, Pi.add_apply, axis]
      ring
    rw [he, show (noise K).H f = _ from plus_H K] at h
    exact h
  · let R := fun a i => ((S a i).val : ℤ) - (T a i).val
    let f := fun x : Pair K => (x.1.val : ℤ) - x.2.val
    have h := diagonal_H μ q (noise K) (S-T) R (by simp [R]) f
    have he : rowValue q R f = axis q S Prod.fst - axis q T Prod.snd := by
      funext x i
      simp only [rowValue, R, f, Pi.sub_apply, axis]
      ring
    rw [he, show (noise K).H f = _ from minus_H K] at h
    exact h

include hq in
theorem rectangular_cost (hk : 2^20 ≤ K) :
    product.L (rectangular μ q S T K) ≤ product.L (profile μ S T) +
      m * ((log₂ 5 - product.r)/2 + 4/K) := by
  have hp : 0 < K := by omega
  have hp' : 0 < (K:ℝ) := by exact_mod_cast hp
  obtain ⟨hs,ht,hj,hu,hv,hd⟩ := rectangular_increments μ q S T K
  have hdg := binomial_lower hp
  rw [show 2*(K:ℝ)/4 = 2*(K/4) by ring] at hdg
  have hm : 0 ≤ (m:ℝ) := by positivity
  have ha := mul_le_mul_of_nonneg_left (binomial_upper K) hm
  have hb := mul_le_mul_of_nonneg_left hdg hm
  have hw : 2 ≤ product.r ∧ product.r ≤ 3 := by norm_num [product,row]
  have hc := mul_le_mul_of_nonneg_left (comparison hp' hw.1 hw.2) hm
  norm_num [Weights.L, product, row] at hb hc ⊢
  linarith only [hs, ht, hj, hu, hv, hd, ha, hb, hc]

theorem mixed_cost {P : Profile} {a : ℝ} (h : Mixed P a) :
    product.L P < (3-product.r)/3 * log₂ 3 * a := by
  induction h with
  | @finite Ω _ μ m K q _ S T k hm _ hk h =>
    have hr := blocks_bound μ S T h (by infer_instance)
    have hn : (2:ℝ)^20 ≤ K := by exact_mod_cast hk
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
    have hf := mul_lt_mul_of_pos_left (product_margin hn) hm'
    linarith only [hr, hf, rectangular_cost μ q S T hk]
  | @broad Ω A _ _ _ μ S T m k u v hm hd h =>
    have hr := blocks_bound μ S T h (by infer_instance)
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
    have hf := mul_lt_mul_of_pos_left (product_gaussian hd) hm'
    have he : product.L (lift (profile μ S T) m u v) =
        product.L (profile μ S T) + m * product.L (gaussian u v) := by
      simp only [Weights.L, lift]
      ring
    linarith only [hr, hf, he]
  | @append P Q a b _ _ ih jh =>
    have he : product.L (combine P Q) = product.L P + product.L Q := by
      simp only [Weights.L, combine]
      ring
    rw [he, mul_add]
    exact add_lt_add ih jh

lemma mixed_negative {P : Profile} {a : ℝ} (h : Mixed P a) (ha : a ≤ 0) :
    product.L P < 0 := by
  apply (mixed_cost h).trans_le
  have hc : 0 ≤ (3-product.r)/3 := by norm_num [product,row]
  have hl : 0 ≤ log₂ 3 := div_nonneg (Real.log_nonneg (by norm_num))
    (Real.log_nonneg (by norm_num))
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc hl) ha

theorem mixed_bound {P : Profile} {a : ℝ} (h : Mixed P a) (ha : a ≤ 0)
    (hd : P.D > P.M) (hj : 2 * P.M > P.J) : P.rate < 1.727607151844 := by
  exact (Weights.compare product_weights.1 (mixed_negative h ha) hd hj).trans product_weights.2

theorem mixed_limit {P : Profile} {a r : ℝ} (h : Mixed P a) (ha : a ≤ 0)
    (hr : LimitingRate P r) : r ≤ 1.727607151844 := by
  apply le_trans _ product_weights.2.le
  have hn := mixed_negative h ha
  obtain ⟨hr',ha',hb,hc,hd,hs⟩ := product_weights.1
  have hp : 0 < 1 + product.r := by positivity
  have h₁ : P.s ≤ P.M := le_max_of_le_left (le_max_left ..)
  have h₂ : P.t ≤ P.M := le_max_of_le_left (le_max_right ..)
  have h₃ : P.plus ≤ P.M := le_max_of_le_right (le_max_left ..)
  have h₄ : P.minus ≤ P.M := le_max_of_le_right (le_max_right ..)
  apply hr.le ((le_div_iff₀ hp).mpr (by linarith only [hr']))
    ((div_le_iff₀ hp).mpr (by linarith only [hr']))
  field_simp
  unfold Weights.L at hn
  linarith only [hn, mul_le_mul_of_nonneg_left h₁ ha', mul_le_mul_of_nonneg_left h₂ hb,
    mul_le_mul_of_nonneg_left h₃ hc, mul_le_mul_of_nonneg_left h₄ hd, congrArg (· * P.M) hs]

include hq in
theorem rectangular_limit (hm : 1 ≤ m) (he : Even K) (hk : 2^20 ≤ K)
    (h : ProdClass μ S T m) {r : ℝ} (hr : LimitingRate (rectangular μ q S T K) r) :
    r ≤ 1.727607151844 := by
  obtain ⟨k,hk',hb⟩ := h
  exact mixed_limit (Mixed.finite μ q S T hm he hk hb) (sub_nonpos.mpr hk') hr

/-- In particular, appending two finite blocks computes the profile of
their actual independent product, even for infinite ambient groups. -/
lemma independent_profile {Λ A B : Type} [Fintype Λ] [AddCommGroup A] [AddCommGroup B]
    (ν : Law Λ) (X Y : Ω → A) (U V : Λ → B) :
    profile (independent μ ν) (fun x => (X x.1, U x.2)) (fun x => (Y x.1, V x.2)) =
      combine (profile μ X Y) (profile ν U V) := by
  have hj : (independent μ ν).H (fun x => ((X x.1,U x.2),(Y x.1,V x.2))) =
      μ.H (fun a => (X a,Y a)) + ν.H (fun b => (U b,V b)) := by
    rw [← tensor_H]
    apply Law.equiv
    intro i j
    simp only [Prod.mk.injEq]
    tauto
  simp only [profile, combine, hj]
  congr 1
  · exact tensor_H μ ν X U
  · exact tensor_H μ ν Y V
  · exact tensor_H μ ν (X+Y) (U+V)
  · exact tensor_H μ ν (X-Y) (U-V)
  · simp only [two_nsmul]
    exact tensor_H μ ν (fun a => X a - (Y a + Y a)) (fun b => U b - (V b + V b))

/-- D8's final limit over blocks, after the type and broad-lift steps. -/
theorem mixed_block_limit {P : ℕ → Profile} {a x : ℕ → ℝ} {r : ℝ}
    (h : ∀ i, Mixed (P i) (a i)) (ha : ∀ i, a i ≤ 0)
    (hr : ∀ i, LimitingRate (P i) (x i))
    (hx : Filter.Tendsto x Filter.atTop (nhds r)) : r ≤ 1.727607151844 :=
  block_limit hx fun i => mixed_limit (h i) (ha i) (hr i)

end C3c.LayerR.R4
