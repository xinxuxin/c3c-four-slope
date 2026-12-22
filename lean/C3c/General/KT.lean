module

public import C3c.General.Defs

@[expose] public section
noncomputable section
namespace C3c.General

open Cond292.Law
open scoped Classical
variable {Ω G : Type} [Fintype Ω] [AddCommGroup G] (μ : Cond292.Law Ω) (S T : Ω → G)

lemma info_nonneg {A B : Type} (f : Ω → A) (g : Ω → B) : 0 ≤ info μ f g :=
  sub_nonneg.mpr (μ.joint_le f g)

/-- G1. Keep the three information terms in the conditional copy proof
of weightedKT. All four quantities here use the same units (nats). -/
theorem deficit_info :
    let X := S - T
    let ν := μ.copies X
    let a : Copies X → Ω := fun z => z.val.1
    let b : Copies X → Ω := fun z => z.val.2
    let Q := fun z => (S + T) (a z) - T (b z)
    info ν (S ∘ a) (S ∘ b) + info ν ((S + T) ∘ a) (T ∘ b) + info ν Q (T ∘ a) ≤
      deficit (μ.profile S T) := by
  let X := S - T
  let ν := μ.copies X
  let a : Copies X → Ω := fun z => z.val.1
  let b : Copies X → Ω := fun z => z.val.2
  let U i := (S i, T i)
  let V z := (U (a z), U (b z))
  let P := S + T
  let D := S - 2 • T
  let Q z := P (a z) - T (b z)
  have rel (z : Copies X) : S (a z) - T (a z) = S (b z) - T (b z) := z.property
  have hQ (z : Copies X) : Q z = 2 • S (a z) - S (b z) := by
    have h := rel z
    change S (a z) + T (a z) - T (b z) = _
    rw [two_nsmul]
    exact sub_eq_iff_eq_add.mpr (by
      rw [show T (a z) = S (a z) - (S (b z) - T (b z)) by rw [← h]; abel]
      abel)
  have hD (z : Copies X) : D (b z) = Q z - 2 • T (a z) := by
    change S (b z) - 2 • T (b z) = S (a z) + T (a z) - T (b z) - 2 • T (a z)
    rw [show S (b z) = S (a z) - T (a z) + T (b z) by rw [rel]; abel]
    abel
  have l (f : Ω → G) : ν.H (f ∘ a) = μ.H f :=
    μ.H_transport ν a (μ.copy_left X) f
  have r (f : Ω → G) : ν.H (f ∘ b) = μ.H f :=
    μ.H_transport ν b (μ.copy_right X) f
  have hj : ν.H (U ∘ b) = μ.H U := μ.H_transport ν b (μ.copy_right X) U
  have hv : ν.H V = 2 * μ.H U - μ.H X :=
    μ.copies_entropy X U (fun i j h => by
      obtain ⟨hs,ht⟩ := Prod.mk.inj h
      simp [X,hs,ht])
  have h₁ := ν.submod V (fun z => (S (a z), S (b z))) (fun z => (P (a z), T (b z))) Q
    (fun i j h => by
      obtain ⟨hs,ht⟩ := Prod.mk.inj h
      rw [hQ, hQ, hs, ht])
    (fun i j h => by
      obtain ⟨hs,ht⟩ := Prod.mk.inj h
      simp [Q, hs, ht])
    (fun i j h h' => by
      obtain ⟨hs,hs'⟩ := Prod.mk.inj h
      obtain ⟨hp,ht'⟩ := Prod.mk.inj h'
      change S (a i) + T (a i) = S (a j) + T (a j) at hp
      rw [hs] at hp
      simp [V, U, hs, hs', ht', add_left_cancel hp])
  have h₂ := ν.submod V (fun z => (Q z, T (a z))) (U ∘ b) (D ∘ b)
    (fun i j h => by
      obtain ⟨hq,ht⟩ := Prod.mk.inj h
      simp only [Function.comp_apply, hD, hq, ht])
    (fun i j h => by
      obtain ⟨hs,ht⟩ := Prod.mk.inj h
      simp [D, hs, ht])
    (fun i j h h' => by
      obtain ⟨hq,ht⟩ := Prod.mk.inj h
      obtain ⟨hs',ht'⟩ := Prod.mk.inj h'
      have hs : S (a i) = S (a j) := by
        have he := rel i
        rw [ht, hs', ht', ← rel j] at he
        exact sub_left_inj.mp he
      simp [V,U,hs,ht,hs',ht'])
  rw [r, hj] at h₂
  change info ν (S ∘ a) (S ∘ b) + info ν (P ∘ a) (T ∘ b) + info ν Q (T ∘ a) ≤
    2*μ.H S + 2*μ.H T + μ.H P + 2*μ.H X - μ.H D - 3*μ.H U
  unfold info
  rw [l, r, l, r, l]
  simp only [Function.comp_apply]
  linarith only [h₁, h₂, hv]

lemma deficit_nonneg : 0 ≤ deficit (μ.profile S T) := by
  have h := μ.weightedKT S T
  dsimp only [deficit] at *
  linarith

end C3c.General
