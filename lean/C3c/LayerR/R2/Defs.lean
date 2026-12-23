module

public import C3c.Classes.Lattice
public import C3c.Classes.Limits
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Lattice sampling for the broad lift. All entropies are in bits.
The reference mesh is the full integer grid, before restriction to Λ. -/

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology
open scoped Classical

variable {W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]

/-- A finite random variable, allowing the finite support to depend on the mesh. -/
structure Sample (X : Type) where
  I : Type
  [finite : Fintype I]
  law : Law I
  val : I → X

attribute [instance] Sample.finite

variable {X Y : Type}

def Sample.mass (p : Sample X) := p.law.mass p.val
def Sample.H (p : Sample X) := p.law.H p.val
def Sample.supp (p : Sample X) := Finset.univ.image p.val
def Sample.map (p : Sample X) (f : X → Y) : Sample Y := ⟨_, p.law, f ∘ p.val⟩

def times {I : Type} [Fintype I] (μ : Law Ω) (ν : Law I) : Law (Ω × I) where
  p i := μ.p i.1 * ν.p i.2
  pos i := mul_pos (μ.pos _) (ν.pos _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, ν.total, μ.total]

def mix (μ : Law Ω) (p : Sample X) (f : Ω → X → Y) : Sample Y :=
  ⟨_, times μ p.law, fun i => f i.1 (p.val i.2)⟩

/-- For compact cutoffs u and s are K^(dim W) and K^(dim G).
A fixed finite collection of translates fits in a box with O(s) outputs
and O(u/s) points per fibre. -/
def Boxes (p : ℕ → Sample W) (F : W →+ G) (u s : ℕ → ℝ) : Prop :=
  ∀ D : Finset W, ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∃ B : Finset W,
    (∀ z ∈ D, ∀ x ∈ (p k).supp, x + z ∈ B) ∧
    (B.image F).card ≤ C * s k ∧
    ∀ y, ((B.filter fun x => F x = y).card : ℝ) * s k ≤ C * u k

/-- Scaled samples are bounded and uniformly insensitive to fixed mesh shifts.
q is exactly p restricted to Λ and renormalized (for all sufficiently fine meshes). -/
structure Mesh (Λ : AddSubgroup W) (p q : ℕ → Sample W) (u : ℕ → ℝ) : Prop where
  pos : ∀ᶠ k in atTop, 0 < u k
  bounded : ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x, u k * (p k).mass x ≤ C
  shifts : ∀ z : W, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x,
    |u k * (p k).mass (x + z) - u k * (p k).mass x| ≤ ε
  restrict : ∀ᶠ k in atTop, ∃ a : ℝ, 0 < a ∧ ∀ x,
    a * (q k).mass x = if x ∈ Λ then (p k).mass x else 0

def residue (H : AddSubgroup G) (Q : G →+ V) (R : Ω → V) :=
  fun i => QuotientAddGroup.mk' (H.map Q) (R i)

open Lattice

def effective (Λ : AddSubgroup (G × G)) := A Λ ⊔ B Λ

/-- Six entropy differences from the full-grid noise, in the original ambient lattice. -/
def correction (Λ : AddSubgroup (G × G)) (Q : G →+ V) (μ : Law Ω) (R T₀ : Ω → V) :
    Profile :=
  let h := fun (F : G × G →+ G) (X : Ω → V) =>
    μ.H (residue (Λ.map F) Q X) - bits (Λ.map F)
  ⟨h S R, h T T₀, h (S+T) (R+T₀), h (S-T) (R-T₀), h (S-2 • T) (R-2 • T₀),
    μ.H (fun i => (R i, T₀ i)) - bits Λ⟩

end C3c.LayerR.R2
