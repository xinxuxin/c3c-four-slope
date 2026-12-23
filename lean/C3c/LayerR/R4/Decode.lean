module

public import C3c.LayerR.R4.Entropy

/-! Rectangular decoding. For a diagonal it suffices to recover the
residue from the output and the noise from the output and the input. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.R4
open C3c.Classes C3c.Classes.FiniteNoise Finset
open scoped Classical

variable {Ω A : Type} [Fintype Ω] [Fintype A] {m K : ℕ}
  (μ : Law Ω) (q : Fin m → ℕ) [hq : ∀ i, NeZero (q i)]

def rowValue (R : Ω → Fin m → ℤ) (f : A → ℤ)
    (x : Ω × (Fin m → A)) (i : Fin m) := R x.1 i + (q i : ℤ) * f (x.2 i)

omit [Fintype Ω] [Fintype A] hq in
lemma row_mod (R : Ω → Fin m → ℤ) (f : A → ℤ) (x : Ω × (Fin m → A)) (i : Fin m) :
    (rowValue q R f x i : ZMod (q i)) = (R x.1 i : ZMod (q i)) := by
  simp [rowValue]

omit [Fintype Ω] [Fintype A] in
include hq in
lemma row_cancel (R : Ω → Fin m → ℤ) (f : A → ℤ)
    (x y : Ω × (Fin m → A)) (h : R x.1 = R y.1) :
    rowValue q R f x = rowValue q R f y ↔ (fun i => f (x.2 i)) = fun i => f (y.2 i) := by
  simp only [funext_iff, rowValue, h, add_right_inj]
  apply forall_congr'
  intro i
  simp [(hq i).out]

omit [Fintype Ω] in
include hq in
lemma axis_decode (X : Ω → Residue q) (f : Pair K → Fin (K+1))
    (x y : Ω × (Fin m → Pair K)) :
    axis q X f x = axis q X f y ↔
      X x.1 = X y.1 ∧ (fun i => f (x.2 i)) = fun i => f (y.2 i) := by
  let R : Ω → Fin m → ℤ := fun a i => (X a i).val
  let g : Pair K → ℤ := fun a => (f a).val
  change rowValue q R g x = rowValue q R g y ↔ _
  have hr (hx : X x.1 = X y.1) : R x.1 = R y.1 := by simp [R, hx]
  constructor
  · intro he
    have hx : X x.1 = X y.1 := by
      funext i
      have hh := congrArg (fun u : Fin m → ℤ => (u i : ZMod (q i))) he
      simpa only [row_mod, R, Int.cast_natCast, ZMod.natCast_zmod_val] using hh
    refine ⟨hx, ?_⟩
    simpa only [g, funext_iff, Int.natCast_inj, Fin.val_inj] using
      (row_cancel q R g x y (hr hx)).mp he
  · rintro ⟨hx,hy⟩
    apply (row_cancel q R g x y (hr hx)).mpr
    exact funext fun i => congrArg (fun a : Fin (K+1) => (a.val : ℤ)) (congrFun hy i)

include hq in
lemma axis_H (X : Ω → Residue q) (f : Pair K → Fin (K+1)) :
    (independent μ (copies m (noise K))).H (axis q X f) =
      μ.H X + m * (noise K).H f := by
  rw [← copies_H (noise K) f, ← tensor_H]
  apply Law.equiv
  intro x y
  rw [axis_decode, Prod.mk.injEq]

include hq in
lemma joint_H (S T : Ω → Residue q) (K : ℕ) :
    (independent μ (copies m (noise K))).H
      (fun x => (axis q S Prod.fst x, axis q T Prod.snd x)) =
      μ.H (fun i => (S i,T i)) + m * (2 * (binom K).H id) := by
  have hn : (noise K).H id = 2 * (binom K).H id := by
    rw [two_mul]
    exact tensor_H (binom K) (binom K) id id
  rw [← hn, ← copies_H (noise K) id, ← tensor_H]
  apply Law.equiv
  intro x y
  simp only [Prod.mk.injEq, axis_decode, id_eq]
  have hp : x.2 = y.2 ↔ (∀ i, (x.2 i).1 = (y.2 i).1) ∧
      (∀ i, (x.2 i).2 = (y.2 i).2) := by
    rw [funext_iff]
    simp only [Prod.ext_iff, forall_and]
  simp only [funext_iff] at hp ⊢
  tauto

include hq in
lemma diagonal_H (ν : Law A) (X : Ω → Residue q) (R : Ω → Fin m → ℤ)
    (hR : ∀ a i, (R a i : ZMod (q i)) = X a i) (f : A → ℤ) :
    μ.H X + m * ν.H f ≤ (independent μ (copies m ν)).H (rowValue q R f) := by
  let ρ := independent μ (copies m ν)
  let F := rowValue q R f
  have h := submod ρ Prod.fst F (fun x => X x.1)
    (fun _ _ e => congrArg X e) (by
      intro x y e
      funext i
      rw [← hR, ← hR, ← row_mod q R f x i, ← row_mod q R f y i]
      exact congrArg (fun u : Fin m → ℤ => (u i : ZMod (q i))) e)
  have he : ρ.H (fun x => (x.1,F x)) = μ.H id + m * ν.H f := by
    rw [← copies_H ν f, ← tensor_H]
    apply Law.equiv
    intro x y
    simp only [Prod.mk.injEq, id_eq, F]
    exact and_congr_right fun hxy => row_cancel q R f x y (congrArg R hxy)
  rw [he, left_H μ _ X, show ρ.H Prod.fst = μ.H id from left_H μ _ id] at h
  exact (add_le_add_iff_left (μ.H id)).mp (by linarith only [h])

end C3c.LayerR.R4
