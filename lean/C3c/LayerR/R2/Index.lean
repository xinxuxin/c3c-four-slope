module

public import C3c.LayerR.R2.Defs

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology Real
open scoped Classical

variable {X Y W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]


open Lattice

lemma bits_rel {H U : AddSubgroup G} (hle : H ≤ U) (hH : 0 < H.index) :
    bits H - bits U = log₂ (H.relIndex U) := by
  have hi := AddSubgroup.relIndex_mul_index hle
  rw [← hi] at hH
  have ha := pos_of_mul_pos_left hH (Nat.zero_le _)
  have hb := pos_of_mul_pos_right hH (Nat.zero_le _)
  unfold bits log₂
  rw [← hi, Nat.cast_mul, log_mul (by positivity) (by positivity), add_div, add_sub_cancel_right]

theorem refinement (H U : AddSubgroup G) (hle : H ≤ U) (hH : 0 < H.index)
    (Q : G →+ V) (hQ : Function.Injective Q) (μ : Law Ω) (R : Ω → V) :
    μ.H (residue U Q R) ≤ μ.H (residue H Q R) ∧
    μ.H (residue H Q R) ≤ μ.H (residue U Q R) + (Lattice.bits H - Lattice.bits U) := by
  let K := H.map Q
  let L := U.map Q
  have hkl : K ≤ L := AddSubgroup.map_mono hle
  let e := AddSubgroup.quotientEquivProdOfLE hkl
  let X := residue U Q R
  let Y := residue H Q R
  let Z := fun i => (e (Y i)).2
  have he (i) : e (Y i) = (X i, Z i) := rfl
  have h₁ : μ.H X ≤ μ.H Y := μ.mono fun i j hij => congrArg (fun y => (e y).1) hij
  have hi : 0 < K.relIndex L := by
    rw [show K.relIndex L = H.relIndex U from
      AddSubgroup.relIndex_map_map_of_injective H U hQ]
    exact Nat.pos_of_dvd_of_pos (AddSubgroup.relIndex_dvd_index_of_le hle) hH
  let : Finite (L ⧸ K.addSubgroupOf L) := Nat.finite_of_card_ne_zero hi.ne'
  let := Fintype.ofFinite (L ⧸ K.addSubgroupOf L)
  have hz : μ.H Z ≤ bits H - bits U := by
    rw [bits_rel hle hH, ← AddSubgroup.relIndex_map_map_of_injective H U hQ]
    change μ.H Z ≤ log₂ (Nat.card (L ⧸ K.addSubgroupOf L))
    rw [Nat.card_eq_fintype_card]
    exact μ.H_le_card Z
  let X' := Set.rangeFactorization X
  have hx : μ.H X' = μ.H X := μ.equiv fun i j => Subtype.ext_iff
  refine ⟨h₁, le_trans (μ.mono (Y := fun i => (X' i, Z i)) ?_) ?_⟩
  · intro i j hij
    apply e.injective
    rw [he, he]
    exact Prod.ext (congrArg Subtype.val (Prod.mk.inj hij).1) (Prod.mk.inj hij).2
  · exact (μ.subadd X' Z).trans (add_le_add hx.le hz)

variable (Λ : AddSubgroup (G × G))

/-- Work in the effective axis group for K10. -/
def incl : effective Λ × effective Λ →+ G × G :=
  (effective Λ).subtype.prodMap (effective Λ).subtype

def inner := Λ.comap (incl Λ)

lemma incl_range : (incl Λ).range = (effective Λ).prod (effective Λ) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1.property, y.2.property⟩
  · intro hx
    exact ⟨(⟨x.1,hx.1⟩, ⟨x.2,hx.2⟩), rfl⟩

lemma incl_cover : Λ ≤ (incl Λ).range := by
  rw [incl_range]
  intro x hx
  exact ⟨(le_sup_left : A Λ ≤ effective Λ) ⟨x,hx,rfl⟩,
    (le_sup_right : B Λ ≤ effective Λ) ⟨x,hx,rfl⟩⟩

lemma inner_index : (inner Λ).index * ((effective Λ).index * (effective Λ).index) = Λ.index := by
  rw [inner, AddSubgroup.index_comap, ← AddSubgroup.index_prod, ← incl_range,
    AddSubgroup.relIndex_mul_index (incl_cover Λ)]

lemma inner_map (F : G × G →+ G) (f : effective Λ × effective Λ →+ effective Λ)
    (hf : ∀ x, (f x : G) = F (incl Λ x)) :
    ((inner Λ).map f).map (effective Λ).subtype = Λ.map F := by
  rw [AddSubgroup.map_map, show (effective Λ).subtype.comp f = F.comp (incl Λ)
    from AddMonoidHom.ext hf, ← AddSubgroup.map_map, inner,
    AddSubgroup.map_comap_eq_self (incl_cover Λ)]

lemma inner_top : A (inner Λ) ⊔ B (inner Λ) = ⊤ := by
  apply AddSubgroup.map_injective (effective Λ).subtype_injective
  rw [AddSubgroup.map_sup, A, B, inner_map Λ S S (fun _ => rfl), inner_map Λ T T (fun _ => rfl),
    AddSubgroup.map_top, AddSubgroup.range_subtype]
  rfl

lemma inner_bits (hΛ : 0 < Λ.index) (F : G × G →+ G) (hs : Function.Surjective F)
    (f : effective Λ × effective Λ →+ effective Λ)
    (hf : ∀ x, (f x : G) = F (incl Λ x)) :
    bits (Λ.map F) - bits (effective Λ) = bits ((inner Λ).map f) := by
  have hsub : Λ.map F ≤ effective Λ := by
    rw [← inner_map Λ F f hf]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  rw [bits_rel hsub (Nat.pos_of_dvd_of_pos (Λ.index_map_dvd hs) hΛ),
    ← inner_map Λ F f hf]
  have h := AddSubgroup.relIndex_map_map_of_injective ((inner Λ).map f) ⊤
    (effective Λ).subtype_injective
  rw [AddSubgroup.map_top, AddSubgroup.range_subtype, AddSubgroup.relIndex_top_right] at h
  rw [h]
  rfl

lemma inner_joint (hΛ : 0 < Λ.index) : bits Λ = bits (inner Λ) + 2 * bits (effective Λ) := by
  rw [← inner_index] at hΛ
  have h₁ := pos_of_mul_pos_left hΛ (Nat.zero_le _)
  have h₂ := pos_of_mul_pos_right hΛ (Nat.zero_le _)
  have h₃ := pos_of_mul_pos_left h₂ (Nat.zero_le _)
  unfold bits log₂
  rw [← inner_index, Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  ring
