module

public import C3c.LayerR.R2.Dither

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology Real
open scoped Classical

variable {X Y W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]


omit [AddCommGroup W] [AddCommGroup G] in
lemma independent_pair (μ : Law Ω) (r : Sample W) (tag : Ω → X) (F : W → G) :
    (mix μ r fun i x => (tag i, F x)).H = μ.H tag + (r.map F).H := by
  have h (i : Ω) (j : r.I) :
      (times μ r.law).mass (fun a => (tag a.1, F (r.val a.2))) (tag i, F (r.val j)) =
        μ.mass tag (tag i) * r.law.mass (F ∘ r.val) (F (r.val j)) := by
    unfold Law.mass
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [times, Finset.mul_sum,
      Function.comp_apply, Prod.mk.injEq, ite_mul, mul_ite, zero_mul, mul_zero, ite_and]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by by_cases ha : tag a = tag i <;> simp [ha]
  change (∑ a : Ω × r.I, (times μ r.law).p a * -log₂ ((times μ r.law).mass
    (fun b => (tag b.1, F (r.val b.2))) (tag a.1, F (r.val a.2)))) = _
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  have logpair (i : Ω) (j : r.I) :
      -log₂ (μ.mass tag (tag i) * r.law.mass (F ∘ r.val) (F (r.val j))) =
      -log₂ (μ.mass tag (tag i)) + -log₂ (r.law.mass (F ∘ r.val) (F (r.val j))) := by
    unfold log₂
    have hj := r.law.mass_pos (F ∘ r.val) j
    simp only [Function.comp_apply] at hj
    rw [log_mul (μ.mass_pos tag i).ne' hj.ne', add_div, neg_add]
  simp_rw [logpair]
  simp only [times, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    μ.total, r.law.total, one_mul, mul_assoc]
  rfl

lemma uniform_tag (Λ : AddSubgroup W) [Fintype (W ⧸ Λ)] (F : W →+ G)
    (hF : Function.Surjective F) :
    (uniform (W ⧸ Λ)).H (fun c => QuotientAddGroup.mk' (Λ.map F) (F (rep Λ c))) =
      Lattice.bits (Λ.map F) := by
  let f := QuotientAddGroup.map Λ (Λ.map F) F (by
    intro x hx
    exact ⟨x,hx,rfl⟩)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (Λ.map F) y
    obtain ⟨w, rfl⟩ := hF x
    exact ⟨QuotientAddGroup.mk' Λ w, rfl⟩
  have fe : (fun c => QuotientAddGroup.mk' (Λ.map F) (F (rep Λ c))) = f := by
    funext c
    change f (QuotientAddGroup.mk' Λ (rep Λ c)) = _
    rw [rep_eq]
  rw [fe]
  let : Finite (G ⧸ Λ.map F) := Finite.of_surjective f hf
  let := Fintype.ofFinite (G ⧸ Λ.map F)
  let μ := uniform (W ⧸ Λ)
  have hc (y : G ⧸ Λ.map F) : μ.mass f y = μ.mass f 0 := by
    obtain ⟨c,rfl⟩ := hf y
    unfold Law.mass
    symm
    apply Fintype.sum_equiv (Equiv.addRight c)
    intro i
    simp [μ, uniform, map_add]
  have ht := μ.total_mass f
  simp_rw [hc] at ht
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  have he : μ.mass f 0 = (Fintype.card (G ⧸ Λ.map F) : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right ht
  change μ.H f = _
  unfold Law.H
  simp_rw [hc, he]
  rw [← Finset.sum_mul, μ.total, one_mul, Lattice.bits, AddSubgroup.index_eq_card,
    Nat.card_eq_fintype_card, log₂, log₂, log_inv, neg_div, neg_neg]
