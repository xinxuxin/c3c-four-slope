module

public import C3c.General.Algebra

@[expose] public section
noncomputable section
namespace C3c.General
open Real

lemma first_bound {a b x e : ℝ} (ha : 3/4 ≤ a) (hb : 3/4 ≤ b)
    (hx : x ≤ 1) (hx' : 0 ≤ x) (he : 0 ≤ e) (he' : e ≤ 1/250)
    (h : a*b - e ≤ (a*x + √(e*(1-x^2))) * (b*x + √(e*(1-x^2))) + e) :
    1-x^2 ≤ 16*e := by
  have h₁ : 0 ≤ 1-x^2 := by nlinarith
  have h₂ := sq_sqrt (mul_nonneg he h₁)
  have hab : 9/16 ≤ a*b := by nlinarith
  have ht : a+b ≤ 8/3*(a*b) := by nlinarith
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hs := sqrt_nonneg (e*(1-x^2))
  apply quadratic he he'
  apply le_of_mul_le_mul_left _ (mul_pos ha' hb')
  have hm : (a+b)*x ≤ 8/3*(a*b) := le_trans (mul_le_of_le_one_right (by positivity) hx) ht
  linarith only [h,h₂,mul_le_mul_of_nonneg_right hm hs,
    mul_le_mul_of_nonneg_right hab (mul_nonneg he h₁),mul_le_mul_of_nonneg_right hab he]

lemma second_bound {a b x e : ℝ} (ha : a ≤ 1) (ha' : 0 ≤ a)
    (hb : 3/4 ≤ b) (hb' : b ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1/250) (hw : 1-x^2 ≤ 64*e)
    (h : b*x - √(e*(1-x^2)) ≤ a*b*(a*x + √(e*(1-x^2))) + 2*e) :
    1-a^2 ≤ 28*e := by
  have hs : √(e*(1-x^2)) ≤ 8*e := sqrt_le_iff.mpr
    ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left hw he]⟩
  have hl : 6/7 ≤ x := by nlinarith
  have hab : a*b ≤ 1 := by nlinarith
  have hbx : 9/14 ≤ b*x := by nlinarith
  have h₁ : 0 ≤ 1-a^2 := by nlinarith
  linarith only [h,hs,mul_le_mul_of_nonneg_right hab (sqrt_nonneg (e*(1-x^2))),
    mul_le_mul_of_nonneg_right hbx h₁]

end C3c.General
