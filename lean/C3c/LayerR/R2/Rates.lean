module

public import C3c.LayerR.R2.Defs

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology Real
open scoped Classical

variable {X Y W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]


/-- Coordinatewise entropy differences in D2 order. -/
structure Differences (p q : ℕ → Profile) (E : Profile) : Prop where
  s : Tendsto (fun k => (p k).s - (q k).s) atTop (𝓝 E.s)
  t : Tendsto (fun k => (p k).t - (q k).t) atTop (𝓝 E.t)
  plus : Tendsto (fun k => (p k).plus - (q k).plus) atTop (𝓝 E.plus)
  minus : Tendsto (fun k => (p k).minus - (q k).minus) atTop (𝓝 E.minus)
  D : Tendsto (fun k => (p k).D - (q k).D) atTop (𝓝 E.D)
  J : Tendsto (fun k => (p k).J - (q k).J) atTop (𝓝 E.J)

def add (P Q : Profile) : Profile :=
  ⟨P.s + Q.s, P.t + Q.t, P.plus + Q.plus, P.minus + Q.minus, P.D + Q.D, P.J + Q.J⟩

def shift (t : ℝ) : Profile := ⟨t,t,t,t,t,2*t⟩

variable {p q r : ℕ → Profile} {E P : Profile} {a : ℕ → ℝ}

lemma Differences.trans (h : Differences p q E) (h' : Differences q r P) :
    Differences p r (add E P) := by
  have aux {x y z : ℕ → ℝ} {b c : ℝ}
      (h₁ : Tendsto (fun k => x k - y k) atTop (𝓝 b))
      (h₂ : Tendsto (fun k => y k - z k) atTop (𝓝 c)) :
      Tendsto (fun k => x k - z k) atTop (𝓝 (b+c)) := by
    simpa only [sub_add_sub_cancel] using h₁.add h₂
  exact ⟨aux h.s h'.s, aux h.t h'.t, aux h.plus h'.plus, aux h.minus h'.minus,
    aux h.D h'.D, aux h.J h'.J⟩

lemma Differences.tests (h : Differences p (shift ∘ a) P) :
    Tendsto (fun k => (p k).M - a k) atTop (𝓝 P.M) := by
  simpa only [Profile.M, max_sub_sub_right, Function.comp_apply, shift] using
    (h.s.max h.t).max (h.plus.max h.minus)

/-- Convergence after a common translation suffices for the K11 limit constructor. -/
lemma Differences.pass (hh : Differences p (shift ∘ a) E)
    {x : ℕ → ℝ} {b : ℝ} (seq : ∀ k, LimitingRate (p k) (x k))
    (hx : Tendsto x atTop (𝓝 b)) : LimitingRate E b := by
  refine LimitingRate.limit p x seq ?_ ?_ hx
  · apply (hh.D.sub hh.tests).congr'
    filter_upwards with k
    change (p k).D - a k - ((p k).M - a k) = _
    ring
  · apply (hh.J.sub (hh.tests.const_mul 2)).congr'
    filter_upwards with k
    change (p k).J - 2 * a k - 2 * ((p k).M - a k) = _
    ring

/-- D8. Type limits are taken at each mesh. The ordinary grid may be
centred by any common entropy translation, e.g. m log₂ K. -/
lemma Differences.limit (h : Differences p q E) (h' : Differences q (shift ∘ a) P)
    {x : ℕ → ℝ} {b : ℝ} (cells : ∀ k, TypeRate (p k) (x k))
    (hx : Tendsto x atTop (𝓝 b)) : LimitingRate (add E P) b := by
  exact (h.trans h').pass (fun k => .cell (cells k)) hx

/-- Plug in a strict ordinary-noise estimate (K8 or K9) and the effective
residue comparison from K10. K11 handles the rate denominator. -/
lemma rate_bound {w : Weights} (hw : w.admissible) {R : Profile}
    (hcost : w.L E ≤ w.L R) (hstrict : w.L R + w.L P < 0)
    {b : ℝ} (hb : LimitingRate (add E P) b) : b ≤ (1+2*w.r)/(1+w.r) := by
  let Q := add E P
  have he : w.L Q = w.L E + w.L P := by
    simp only [Q, add, Weights.L]
    ring
  have hl : w.L Q < 0 := by linarith only [he,hcost,hstrict]
  obtain ⟨hr,ha,hb',hc,hd,hs⟩ := hw
  have hpos : 0 < 1+w.r := by positivity
  have h₁ : Q.s ≤ Q.M := le_max_of_le_left (le_max_left ..)
  have h₂ : Q.t ≤ Q.M := le_max_of_le_left (le_max_right ..)
  have h₃ : Q.plus ≤ Q.M := le_max_of_le_right (le_max_left ..)
  have h₄ : Q.minus ≤ Q.M := le_max_of_le_right (le_max_right ..)
  apply hb.le ((le_div_iff₀ hpos).mpr (by linarith only [hr]))
    ((div_le_iff₀ hpos).mpr (by linarith only [hr]))
  change (2-_) * (Q.D-Q.M) + (_-1) * (Q.J-2*Q.M) < 0
  field_simp
  unfold Weights.L at hl
  linarith only [hl, mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb',
    mul_le_mul_of_nonneg_left h₃ hc, mul_le_mul_of_nonneg_left h₄ hd, congrArg (· * Q.M) hs]

end C3c.LayerR.R2
