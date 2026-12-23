module

public import C3c.LayerR.R2.Geometry
public import C3c.LayerR.R2.Bounds

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology Real
open scoped Classical

variable {X Y W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]


/- D7, with one positive order per axis. -/
variable {m : ℕ} (q : Fin m → ℕ) [∀ j, NeZero (q j)]

abbrev Digits := (j : Fin m) → ZMod (q j)

def diagonal : Vec m →+ Vec m where
  toFun x j := q j * x j
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

def digits (x : Digits q) : Vec m := fun j => (x j).val

def reduce : Vec m →+ Digits q where
  toFun x j := (x j : ZMod (q j))
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

lemma diagonal_inj : Function.Injective (diagonal q) := by
  intro x y h
  exact funext fun j => mul_left_cancel₀
    (show (q j : ℤ) ≠ 0 from by exact_mod_cast NeZero.ne (q j)) (congrFun h j)

omit [∀ j, NeZero (q j)] in
lemma diagonal_range : (diagonal q).range = (reduce q).ker := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    ext j
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_right _ _)
  · intro h
    have he := AddMonoidHom.mem_ker.mp h
    have hd (j : Fin m) : ∃ z : ℤ, x j = (q j : ℤ) * z :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun he j)
    choose z hz using hd
    exact ⟨z, funext fun j => (hz j).symm⟩

lemma reduce_digits (x : Digits q) : reduce q (digits q x) = x := by
  ext j
  change (((x j).val : ℤ) : ZMod (q j)) = x j
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

omit [Fintype Ω] in
lemma digits_canonical (X : Ω → Digits q) (i j : Ω)
    (he : (digits q ∘ X) i - (digits q ∘ X) j ∈ (diagonal q).range) :
    (digits q ∘ X) i = (digits q ∘ X) j := by
  rw [diagonal_range, AddMonoidHom.mem_ker, map_sub, Function.comp_apply,
    Function.comp_apply, reduce_digits, reduce_digits, sub_eq_zero] at he
  exact congrArg (digits q) he

lemma effective_finite (Λ : AddSubgroup (Pair m)) (hΛ : 0 < Λ.index) :
    Finite (Vec m ⧸ (effective Λ).map (diagonal q)) := by
  apply Nat.finite_of_card_ne_zero
  rw [← AddSubgroup.index_eq_card, (effective Λ).index_map_of_injective (diagonal_inj q),
    diagonal_range, AddSubgroup.index_ker]
  have h := inner_index Λ
  have hp := pos_of_mul_pos_right (h.symm ▸ hΛ :
    0 < (inner Λ).index * ((effective Λ).index * (effective Λ).index)) (Nat.zero_le _)
  exact mul_ne_zero (pos_of_mul_pos_left hp (Nat.zero_le _)).ne' Nat.card_pos.ne'

end C3c.LayerR.R2
