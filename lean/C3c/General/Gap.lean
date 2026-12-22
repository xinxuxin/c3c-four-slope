module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace C3c.General
open Real Set Filter Topology

def gap (p : ℝ) :=
  7 * binEntropy (5/7*p) - 7*p*binEntropy (5/7) - 81/20*binEntropy p

lemma gap_end : 0 ≤ gap (1/5) := by
  have h := log_lt_log (by positivity : (0:ℝ) < 3^600 * 5^305)
    (show (3:ℝ)^600 * 5^305 < 7^560 * 2^88 by exact_mod_cast (show (3:ℕ)^600 * 5^305 < 7^560 * 2^88 by decide +kernel))
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at h
  norm_num at h
  simp only [gap, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog]
  rw [show (5:ℝ)/7*(1/5) = 1/7 by norm_num, show (1:ℝ)-1/7 = 6/7 by norm_num,
    show (1:ℝ)-5/7 = 2/7 by norm_num, show (1:ℝ)-1/5 = 4/5 by norm_num]
  simp only [log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (7:ℝ) ≠ 0),
    log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0), log_one]
  rw [log_div (by norm_num : (6:ℝ) ≠ 0) (by norm_num : (7:ℝ) ≠ 0),
    log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (7:ℝ) ≠ 0),
    log_div (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (7:ℝ) ≠ 0),
    log_div (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
    show log 6 = log 2 + log 3 by rw [← log_mul (by norm_num) (by norm_num)]; norm_num,
    show log 4 = log 2 + log 2 by rw [← log_mul (by norm_num) (by norm_num)]; norm_num]
  linarith

lemma gap_concave : ConcaveOn ℝ (Icc 0 (1/5)) gap := by
  refine (strictConcaveOn_of_deriv2_neg (convex_Icc _ _) ?_ ?_).concaveOn
  · unfold gap
    fun_prop
  intro p hp
  rw [interior_Icc] at hp
  let g (x : ℝ) := 7*((log (1-5/7*x) - log (5/7*x)) * (5/7*1)) -
      7*1*binEntropy (5/7) - 81/20*(log (1-x) - log x)
  have he : deriv gap =ᶠ[𝓝 p] g := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx
    obtain ⟨hx,hx'⟩ := hx
    have d := (hasDerivAt_id' x).const_mul (5/7)
    exact ((((hasDerivAt_binEntropy (p := 5/7*x) (by linarith) (by linarith)).comp x d).const_mul 7).sub
      (((hasDerivAt_id' x).const_mul 7).mul_const (binEntropy (5/7))) |>.sub
      ((hasDerivAt_binEntropy (p := x) (by linarith) (by linarith)).const_mul (81/20))).deriv
  change deriv (deriv gap) p < 0
  rw [he.deriv_eq]
  obtain ⟨hp,hp'⟩ := hp
  have d := hasDerivAt_id' p
  have a := d.const_mul (5/7)
  have dg := ((((((a.const_sub 1).log (by dsimp; linarith)).sub
    (a.log (by dsimp; linarith))).mul_const (5/7*1)).const_mul 7).sub_const
      (7*1*binEntropy (5/7))).sub
    ((((d.const_sub 1).log (by dsimp; linarith)).sub (d.log hp.ne')).const_mul (81/20))
  refine lt_of_eq_of_lt dg.deriv ?_
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 0 < 1-5/7*p := by linarith
  have h₃ : 0 < 7-5*p := by linarith
  field_simp
  linarith

/-- G10. Binary entropy comparison on the entire heavy-atom interval. -/
lemma binary_gap {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/5) :
    binEntropy p / 20 ≤ 7*binEntropy (5/7*p) - 7*p*binEntropy (5/7) - 4*binEntropy p := by
  have h := gap_concave.2 (show (0:ℝ) ∈ Icc 0 (1/5) by norm_num)
    (show (1:ℝ)/5 ∈ Icc 0 (1/5) by norm_num)
    (show 0 ≤ 1-5*p by linarith) (show 0 ≤ 5*p by linarith) (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
    show 5*p*(1/5) = p by ring, show gap 0 = 0 by simp [gap]] at h
  have he := mul_nonneg (show 0 ≤ 5*p by linarith) gap_end
  unfold gap at h he
  linarith

end C3c.General
