module

public import C3c.Classes.Selection
public import C3c.Cond292.LinearHash
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Encodable.Pi

/-! Common linear sampling for the type limit in §3.
The sample space is a matrix times an original edge. Each occupied
cell thus has weight proportional to its number of original edges. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.R1
open Classes Cond292.Hash Finset Real Filter Topology
open scoped Classical

variable {Ω : Type} [Fintype Ω] {p : ℕ} [Fact p.Prime]

/-- A finite pair law on its support, a maximizing test and a prime
preserving distinctions in the one-letter alphabets. -/
structure Source (Ω : Type) [Fintype Ω] (p : ℕ) where
  μ : Classes.Law Ω
  S : Ω → ℤ
  T : Ω → ℤ
  joint : Function.Injective fun x => (S x, T x)
  t : Fin 4
  maximal : μ.H (![S, T, S + T, S - T] t) = (profile μ S T).M
  sep : ∀ f ∈ ([S, T, S + T, S - T, S - 2 • T] : List (Ω → ℤ)),
    ∀ i j, (f i : ZMod p) = f j → f i = f j

def Source.P (s : Source Ω p) := profile s.μ s.S s.T

/-- Integral multiplicities specify admissible lengths for a rational law.
The number of rows of the hash matrix can depend on the length. -/
structure Batch (s : Source Ω p) where
  n : ℕ
  hn : 0 < n
  k : Ω → ℕ
  mult : ∀ x, (k x : ℝ) = n * s.μ.p x
  rows : ℕ

variable {s : Source Ω p}
namespace Batch
variable (B : Batch s)

abbrev Edge := {w : Fin B.n → Ω // ∀ x, Fintype.card {i // w i = x} = B.k x}
abbrev Hashes := Matrix p B.n B.rows
abbrev Draw := B.Hashes × B.Edge
def read (f : Ω → ℤ) (w : B.Edge) : Cond292.Vec B.n := f ∘ w.val
def X := tests (B.read s.S) (B.read s.T) s.t
def D := B.read (s.S - 2 • s.T)
def label := tags (B.read s.S) (B.read s.T) (p := p) (a := B.rows)
def slice (d : B.Draw) := fiber (B.label d.1) d.2
def Q : ℝ := Fintype.card (Tag p B.rows)
def length := log₂ B.Q / B.n

def scale (u : ℝ) := 1 + exp (B.n * u * log 2) * B.Q⁻¹
def load (h : B.Hashes) (i : B.Edge) : ℝ :=
  (((B.slice (h,i)).image B.D).card : ℝ) / B.scale s.P.D +
  (((B.slice (h,i)).filter fun j => B.X j = B.X i).card : ℝ) / B.scale (s.P.J-s.P.M)

/-- One simultaneous bound for all tolerances. The last term controls
the fraction of exceptional edges by the mean fibre size in the cell. -/
def score (d : B.Draw) : ℝ :=
  (Fintype.card B.Edge / B.Q^2 + ∑ i ∈ B.slice d, B.load d.1 i) / (B.slice d).card

def mean (f : B.Draw → ℝ) :=
  (flat B.Hashes).E (fun h => ∑ i, f (h,i)) / Fintype.card B.Edge

def enum (d : B.Draw) := (B.slice d).equivFin.symm
def code (v : Cond292.Vec B.n) : ℕ := Encodable.encode v
def Y (d : B.Draw) (i : Fin (B.slice d).card) := B.code (B.X (B.enum d i))

structure Keep (d : B.Draw) where
  q : ℕ
  hq : 0 < q
  e : Fin q ↪ Fin (B.slice d).card

def allEdges (d : B.Draw) : B.Keep d :=
  ⟨_, card_pos.mpr ⟨d.2, by simp [slice, fiber]⟩, Function.Embedding.refl _⟩

def cell (d : B.Draw) (r : B.Keep d) : Cell where
  n := B.n
  N := (B.slice d).card
  q := r.q
  targets := ((B.slice d).image B.D).card
  hn := B.hn
  hq := r.hq
  hN := by simpa using Fintype.card_le_of_injective r.e r.e.injective
  X := B.Y d ∘ r.e
  D i := ((B.slice d).image B.D).equivFin
    ⟨B.D (B.enum d (r.e i)), mem_image_of_mem _ (B.enum d (r.e i)).property⟩
  M := (profile (Ω := Fin r.q)
    ⟨fun _ => 1/r.q, fun _ => by have := r.hq; positivity,
      by have := r.hq; simp [show (r.q:ℝ) ≠ 0 by positivity]⟩
    (fun i => B.read s.S (B.enum d (r.e i)))
    (fun i => B.read s.T (B.enum d (r.e i)))).M

def passes (b η : ℝ) (d : B.Draw) :=
  ∀ r : B.Keep d, (B.cell d r).OriginalCounts (B.Y d) s.P b B.length η

def failure (b η : ℝ) := B.mean fun d => if B.passes b η d then 0 else 1

end Batch
end C3c.LayerR.R1
