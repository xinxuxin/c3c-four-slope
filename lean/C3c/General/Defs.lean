module

public import C3c.Lower.Defs
public import C3c.Cond292.KT

/-! D1–D6. The public law is on the actual integer pairs. In intermediate
arguments we work on a finite sample space and convert bits to nats. -/

@[expose] public section
noncomputable section

namespace C3c.General

def N (μ : Law (ℤ × ℤ)) : ℕ :=
  (μ.support.image fun z => z.1 - 2 • z.2).card

def ε (n : ℕ) : ℝ := 1 / (125000 * log₂ n)

def deficit (P : Cond292.Profile) : ℝ :=
  2*P.s + 2*P.t + P.p + 2*P.q - P.d - 3*P.j

def info {Ω A B : Type} [Fintype Ω] (μ : Cond292.Law Ω) (f : Ω → A) (g : Ω → B) :=
  μ.H f + μ.H g - μ.H (fun i => (f i, g i))

end C3c.General
