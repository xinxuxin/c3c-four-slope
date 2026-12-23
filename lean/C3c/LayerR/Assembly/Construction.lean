module

public import C3c.LayerR.R1.Statement
public import C3c.LayerR.R2.Concrete
public import C3c.LayerR.R3.Statement
public import C3c.LayerR.R4.Statement

/-! Actual finite parents and the order of limits in r5 §§3–4. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 Filter Topology Matrix
open scoped Classical

/-- A finite vector parent, possibly with repeated outputs. -/
structure Table where
  Ω : Type
  [fin : Fintype Ω]
  G : Type
  [group : AddCommGroup G]
  μ : Law Ω
  S : Ω → G
  T : Ω → G

attribute [instance] Table.fin Table.group

def Table.P (t : Table) := profile t.μ t.S t.T

def Table.tensor (t u : Table) : Table where
  Ω := t.Ω × u.Ω
  G := t.G × u.G
  μ := R4.independent t.μ u.μ
  S i := (t.S i.1, u.S i.2)
  T i := (t.T i.1, u.T i.2)

variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]

/-- An exact type, one common matrix, and a uniform retained subset of
an occupied cell. The deterministic alternative is exactly the three
eventual estimates of §3. The score alternative uses R1 sampling. -/
def Restricted (s : R1.Source ι p) (x : ℝ) : Prop :=
  ∃ (A : ℕ → R1.Batch s) (b δ : ℝ) (d : ∀ i, (A i).Draw)
    (r : ∀ i, (A i).Keep (d i)),
    0 ≤ b ∧ 0 < δ ∧
    Tendsto (fun i => ((A i).n : ℝ)) atTop atTop ∧
    Tendsto (fun i => (A i).length) atTop (𝓝 b) ∧
    ((∃ c, ∀ᶠ i in atTop, (A i).score (d i) ≤ c) ∨
      (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, (A i).passes b η (d i))) ∧
    (∀ᶠ i in atTop, δ ≤ ((A i).cell (d i) (r i)).test) ∧
    Tendsto (fun i => log₂ ((A i).slice (d i)).card / (A i).n -
      ((A i).cell (d i) (r i)).R) atTop (𝓝 0) ∧
    Tendsto (fun i => ((A i).cell (d i) (r i)).out /
      ((A i).cell (d i) (r i)).test) atTop (𝓝 x)

/-- Encoding preserves equality on the five alphabets. The source law
is the pushforward to distinct pairs, with integral counts in each batch. -/
def Encoded (t : Table) (ν : Law t.Ω) (x : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (l : ℕ) (_ : Fact l.Prime)
    (s : R1.Source I l) (e : t.Ω → I),
    (∀ i, s.μ.p i = ν.mass e i) ∧
    (∀ (a : Row) i j, a.form (s.S (e i), s.T (e i)) = a.form (s.S (e j), s.T (e j)) ↔
      a.form (t.S i,t.T i) = a.form (t.S j,t.T j)) ∧ Restricted s x

/-- Rational approximation at a fixed finite parent. Constant sequences
include rational parents directly. -/
def FiniteRate (t : Table) (r : ℝ) : Prop :=
  ∃ (ν : ℕ → Law t.Ω) (x : ℕ → ℝ), (∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (t.μ.p i))) ∧
    (∀ j, Encoded t (ν j) (x j)) ∧ Tendsto x atTop (𝓝 r)

abbrev Family := ℕ → ℕ → Table

/-- Type limit first, then finer meshes at each cutoff, then remove
the cutoff. Passing to subsequences is allowed at both stages. -/
def BroadRate (F : Family) (r : ℝ) : Prop :=
  ∃ (n : ℕ → ℕ) (k : ℕ → ℕ → ℕ) (x : ℕ → ℕ → ℝ) (y : ℕ → ℝ),
    Tendsto n atTop atTop ∧ (∀ i, Tendsto (k i) atTop atTop) ∧
    (∀ i j, FiniteRate (F (n i) (k i j)) (x i j)) ∧
    (∀ i, Tendsto (x i) atTop (𝓝 (y i))) ∧ Tendsto y atTop (𝓝 r)

variable {m : ℕ}

/-- Unnormalized centred nonsingular Gaussian. -/
def bell (C : R3.Covariance m) (z : Space m) : ℝ :=
  let v := Sum.elim z.1 z.2
  Real.exp (-(v ⬝ᵥ C⁻¹ *ᵥ v) / 2)

/-- A fixed residue pair, arbitrary full-rank lattice and continuous
compact cutoffs of a single Gaussian density. -/
structure Lift where
  m : ℕ
  hm : 1 ≤ m
  Ω : Type
  [fin : Fintype Ω]
  μ : Law Ω
  q : Fin m → ℕ
  [nz : ∀ j, NeZero (q j)]
  X : Ω → Digits q
  Y : Ω → Digits q
  L : AddSubgroup (Pair m)
  index : 0 < L.index
  C : R3.Covariance m
  pd : C.PosDef
  f : ℕ → Cutoff m
  bound : ∀ n z, (f n).f z ≤ bell C z
  approx : ∀ z, Tendsto (fun n => (f n).f z) atTop (𝓝 (bell C z))

attribute [instance] Lift.fin Lift.nz

namespace Lift
variable (b : Lift)

def left := residue (effective b.L) (diagonal b.q) (digits b.q ∘ b.X)
def right := residue (effective b.L) (diagonal b.q) (digits b.q ∘ b.Y)

def sample (n k : ℕ) := lifted ((b.f n).grid b.L k) (diagonal b.q) b.μ
  (digits b.q ∘ b.X) (digits b.q ∘ b.Y)

def tables : Family := fun n k =>
  let p := b.sample n k
  { Ω := p.I, G := Vec b.m, μ := p.law, S := fun i => (p.val i).1, T := fun i => (p.val i).2 }

def binaryClass := Bin b.μ b.left b.right (1/50000) b.m
def excessClass := Exc b.μ b.left b.right 2 b.m

end Lift

/-- Independent products are taken before the single common restriction.
The real index tracks residue allocation minus noise dimension. -/
inductive ProductFamily : Family → ℝ → Prop
  | broad (b : Lift) {a : ℝ} (h : Blocks b.μ b.left b.right a) :
      ProductFamily b.tables (a - b.m)
  | finite {Ω : Type} [Fintype Ω] (μ : Law Ω) {m K : ℕ} (q : Fin m → ℕ)
      [∀ j, NeZero (q j)] (X Y : Ω → R4.Residue q) {a : ℝ}
      (hm : 1 ≤ m) (he : Even K) (hk : 2^20 ≤ K) (h : Blocks μ X Y a) :
      ProductFamily (fun _ _ =>
        { Ω := Ω × (Fin m → R4.Pair K), G := Vec m,
          μ := R4.independent μ (R4.copies m (R4.noise K)),
          S := R4.axis q X Prod.fst, T := R4.axis q Y Prod.snd }) (a - m)
  | append {F G : Family} {a b : ℝ} (l : ProductFamily F a) (r : ProductFamily G b) :
      ProductFamily (fun n k => (F n k).tensor (G n k)) (a + b)

end C3c.LayerR.Assembly
