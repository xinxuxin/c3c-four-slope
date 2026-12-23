module

public import C3c.LayerR.R2.Index

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology Real
open scoped Classical

variable {X Y W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]


open Lattice

/-- K10 expressed as a comparison of two full entropy profiles.
The common log index t cancels by admissibility. -/
lemma pay (L : AddSubgroup (G × G)) (w : Weights) (P E : Profile) (t : ℝ)
    (hw : w.admissible) (hc : cost L w (bits (L.map (S - 2 • T))) ≤ -bits (L.map (S - 2 • T)))
    (hs : P.s ≤ E.s + (bits (A L) + t))
    (ht : P.t ≤ E.t + (bits (B L) + t))
    (hp : P.plus ≤ E.plus + (bits (L.map (S + T)) + t))
    (hm : P.minus ≤ E.minus + (bits (L.map (S - T)) + t))
    (hd : E.D ≤ P.D - t) (hj : E.J = P.J - (bits L + 2 * t)) :
    w.L E ≤ w.L P := by
  obtain ⟨_,ha,hb,hc',hd',he⟩ := hw
  unfold Weights.L
  unfold cost at hc
  rw [hj]
  linarith only [hc, hd, mul_le_mul_of_nonneg_left hs ha, mul_le_mul_of_nonneg_left ht hb,
    mul_le_mul_of_nonneg_left hp hc', mul_le_mul_of_nonneg_left hm hd', congrArg (· * t) he]

omit [Fintype Ω] in
lemma canonical (U : AddSubgroup G) (Q : G →+ V) (R : Ω → V)
    (hR : ∀ i j, R i - R j ∈ Q.range → R i = R j) (i j : Ω) :
    residue U Q R i = residue U Q R j ↔ R i = R j := by
  constructor
  · intro h
    apply hR
    apply (U.map_le_range Q)
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' _ _ = 0
    rw [map_sub]
    exact sub_eq_zero.mpr h
  · exact congrArg (QuotientAddGroup.mk' _)
/-- K10 pays for all actual cosets, including for a proper effective axis group. -/
theorem three_bounds (Λ : AddSubgroup (G × G)) (hΛ : 0 < Λ.index)
    (Q : G →+ V) (hQ : Function.Injective Q) (μ : Law Ω) (R T₀ : Ω → V)
    (hR : ∀ i j, R i - R j ∈ Q.range → R i = R j)
    (hT : ∀ i j, T₀ i - T₀ j ∈ Q.range → T₀ i = T₀ j) :
    let P := profile μ (residue (effective Λ) Q R) (residue (effective Λ) Q T₀)
    let E := correction Λ Q μ R T₀
    binary.L E ≤ binary.L P ∧ product.L E ≤ product.L P ∧ excess.L E ≤ excess.L P := by
  intro P E
  let U := effective Λ
  let L := inner Λ
  have hi : 0 < L.index := pos_of_mul_pos_left
    ((inner_index Λ).symm ▸ hΛ : 0 < L.index * (U.index * U.index)) (Nat.zero_le _)
  have test (F : G × G →+ G) (f : U × U →+ U) (hf : ∀ x, (f x : G) = F (incl Λ x))
      (hs : Function.Surjective F) (X : Ω → V) :
      μ.H (residue U Q X) ≤ (μ.H (residue (Λ.map F) Q X) - bits (Λ.map F)) +
        (bits (L.map f) + bits U) := by
    have hsub : Λ.map F ≤ U := by
      rw [← inner_map Λ F f hf]
      exact fun _ ⟨x,_,hx⟩ => hx ▸ x.property
    have h := (refinement _ U hsub (Nat.pos_of_dvd_of_pos (Λ.index_map_dvd hs) hΛ)
      Q hQ μ X).1
    rw [← show bits (Λ.map F) = bits (L.map f) + bits U from
      sub_eq_iff_eq_add.mp (inner_bits Λ hΛ F hs f hf), sub_add_cancel]
    exact h
  have hs := test S S (fun _ => rfl) (fun x => ⟨(x,0),rfl⟩) R
  have ht := test T T (fun _ => rfl) (fun x => ⟨(0,x),rfl⟩) T₀
  have hp := test (S+T) (S+T) (fun _ => rfl)
    (fun x => ⟨(x,0), add_zero x⟩) (R+T₀)
  have hm := test (S-T) (S-T) (fun _ => rfl)
    (fun x => ⟨(x,0), sub_zero x⟩) (R-T₀)
  rw [show residue U Q (R+T₀) = residue U Q R + residue U Q T₀ from
    funext fun i => map_add _ (R i) (T₀ i)] at hp
  rw [show residue U Q (R-T₀) = residue U Q R - residue U Q T₀ from
    funext fun i => map_sub _ (R i) (T₀ i)] at hm
  have hd : E.D ≤ P.D - bits U := by
    have hsub : Λ.map (S - 2 • T) ≤ U := by
      rintro _ ⟨x,hx,rfl⟩
      exact U.sub_mem ((le_sup_left : A Λ ≤ U) ⟨x,hx,rfl⟩)
        (U.nsmul_mem ((le_sup_right : B Λ ≤ U) ⟨x,hx,rfl⟩) 2)
    have hsurj : Function.Surjective (S - 2 • T : G × G →+ G) :=
      fun x => ⟨(x,0), show x - 2 • (0 : G) = x by simp⟩
    have hh := (refinement _ U hsub (Nat.pos_of_dvd_of_pos (Λ.index_map_dvd hsurj) hΛ)
      Q hQ μ (R - 2 • T₀)).2
    rw [show residue U Q (R - 2 • T₀) =
        (fun i => residue U Q R i - 2 • residue U Q T₀ i) by
      funext i
      simp only [residue, Pi.sub_apply, Pi.smul_apply, map_sub, map_nsmul]] at hh
    exact sub_le_iff_le_add.mpr (hh.trans_eq (by change P.D + (bits (Λ.map (S - 2 • T)) - bits U) = P.D - bits U + _; ring))
  have hj : E.J = P.J - (bits L + 2 * bits U) := by
    have he : μ.H (fun i => (R i,T₀ i)) = P.J := by
      apply μ.equiv
      intro i j
      simp only [Prod.mk.injEq, canonical (effective Λ) Q R hR, canonical (effective Λ) Q T₀ hT]
    exact congrArg₂ (· - ·) he (inner_joint Λ hΛ)
  obtain ⟨hb,hp',he⟩ := three_corrections L (inner_top Λ) hi
  exact ⟨pay L _ P E _ binary_weights.1 hb hs ht hp hm hd hj,
    pay L _ P E _ product_weights.1 hp' hs ht hp hm hd hj,
    pay L _ P E _ excess_weights.1 he hs ht hp hm hd hj⟩

end C3c.LayerR.R2
