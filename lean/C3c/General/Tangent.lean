module

public import C3c.General.Gap

@[expose] public section
noncomputable section
namespace C3c.General
open Real Set

def gain (p c : ℝ) := binEntropy (p*c) - p*binEntropy c

def gainSlope (p c : ℝ) := p*log ((1-p*c)/(p*(1-c)))

lemma gain_deriv {p c : ℝ} (hp : 0 < p) (hp' : p < 1) (hc : 0 < c) (hc' : c < 1) :
    HasDerivAt (gain p) (gainSlope p c) c := by
  have hx : p*c < 1 := by nlinarith
  have h := ((hasDerivAt_binEntropy (p := p*c) (by positivity) hx.ne).comp c
    ((hasDerivAt_id' c).const_mul p)).sub
      ((hasDerivAt_binEntropy hc.ne' hc'.ne).const_mul p)
  unfold gainSlope
  rw [log_div (by linarith) (by positivity),log_mul hp.ne' (by linarith)]
  convert h using 1 <;> try rfl
  rw [log_mul hp.ne' hc.ne']
  ring

lemma gain_convex {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ConvexOn ℝ (Icc 0 1) (gain p) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · unfold gain; fun_prop
  · rw [interior_Icc]
    exact fun _ hx => (gain_deriv hp hp' hx.1 hx.2).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx y hy le
  rw [(gain_deriv hp hp' hx.1 hx.2).deriv,(gain_deriv hp hp' hy.1 hy.2).deriv]
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  unfold gainSlope
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply log_le_log (div_pos (by nlinarith) (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg hp.le (mul_nonneg (sub_nonneg.mpr hp'.le) (sub_nonneg.mpr le))]

lemma gain_tangent {p c : ℝ} (hp : 0 < p) (hp' : p < 1) (hc : c ∈ Icc (0:ℝ) 1) :
    gain p (5/7) + gainSlope p (5/7) * (c-5/7) ≤ gain p c := by
  have hd := gain_deriv hp hp' (by norm_num : (0:ℝ) < 5/7) (by norm_num)
  have hm : (5:ℝ)/7 ∈ Icc (0:ℝ) 1 := by norm_num
  rcases lt_trichotomy c (5/7) with h|h|h
  · have ht := (gain_convex hp hp').slope_le_of_hasDerivAt hc hm h hd
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at ht
    linarith
  · rw [h,sub_self,mul_zero,add_zero]
  · have ht := (gain_convex hp hp').le_slope_of_hasDerivAt hm hc h hd
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at ht
    linarith

lemma gain_weighted {p a b c d : ℝ} (hp : 0 < p) (hp' : p ≤ 1/5)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (h : 5 ≤ 2*a + 2*b + c + 2*d) :
    binEntropy p/20 ≤ 2*gain p a + 2*gain p b + gain p c + 2*gain p d - 4*binEntropy p := by
  have hs : 0 ≤ gainSlope p (5/7) := by
    apply mul_nonneg hp.le
    apply log_nonneg
    rw [le_div_iff₀ (by positivity)]; linarith
  have ht {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) := gain_tangent hp (by linarith) hx
  have hg : binEntropy p/20 ≤ 7*gain p (5/7) - 4*binEntropy p := by
    unfold gain
    rw [mul_comm p (5/7)]
    linarith only [binary_gap hp.le hp']
  linarith only [ht ha, ht hb, ht hc, ht hd,hg,mul_le_mul_of_nonneg_left h hs]

end C3c.General
