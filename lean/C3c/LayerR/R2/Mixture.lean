module

public import C3c.LayerR.R2.Tags
public import C3c.LayerR.R2.Carry

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology Real
open scoped Classical

variable {X Y W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]


/-- Split off the coset read from the output. Within a coset, lift each
difference of representatives back to a fixed element of Λ. -/
lemma mixture_limit (Λ : AddSubgroup W) (hΛ : 0 < Λ.index)
    (F : W →+ G) (Q : G →+ V) (hQ : Function.Injective Q) (μ : Law Ω) (R : Ω → V)
    {p q : ℕ → Sample W} {u s : ℕ → ℝ} (hm : Mesh Λ p q u)
    (hs : ∀ᶠ k in atTop, 0 < s k) (hb : Boxes p F u s) :
    Tendsto (fun k => (mix μ (q k) (fun i x => R i + Q (F x))).H - ((q k).map F).H)
      atTop (𝓝 (μ.H (residue (Λ.map F) Q R))) := by
  let H := (Λ.map F).map Q
  let tag := residue (Λ.map F) Q R
  have ex (i : Ω) : ∃ z ∈ Λ, R i = rep H (tag i) + Q (F z) := by
    have he : R i - rep H (tag i) ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (rep_eq H (tag i)).symm
    obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := he
    exact ⟨z,hz, by rw [he, add_sub_cancel]⟩
  choose z hz he using ex
  let f := fun x : Ω × W => (tag x.1, F x.2)
  have ht := carry_limit μ tag z hz hΛ hm hs hb
  have ht' := ht.add_const (μ.H tag)
  rw [zero_add] at ht'
  apply ht'.congr'
  filter_upwards [hm.support] with k hk
  have h₀ : ((carried μ (q k) 0).map f).H = μ.H tag + ((q k).map F).H := by
    simpa [carried, mix, Sample.map, Sample.H, f, Function.comp_def] using!
      independent_pair μ (q k) tag F
  let out := fun i x => R i + Q (F x)
  have htag (i : Ω) (j : (q k).I) : QuotientAddGroup.mk' H (out i ((q k).val j)) = tag i := by
    have hx : Q (F ((q k).val j)) ∈ H :=
      ⟨_, ⟨_, (hk _ (Sample.mem.mpr ((q k).law.mass_pos (q k).val j))).1, rfl⟩, rfl⟩
    unfold out
    rw [map_add, QuotientAddGroup.mk'_apply H (Q _),
      (QuotientAddGroup.eq_zero_iff _).mpr hx, add_zero]
    rfl
  have hout (i x) : out i x = rep H (tag i) + Q (F (x + z i)) := by
    unfold out
    rw [he i, map_add, map_add, add_comm (Q (F x)), add_assoc]
  have h₁ : ((carried μ (q k) z).map f).H = (mix μ (q k) out).H := by
    apply (times μ (q k).law).equiv
    rintro ⟨i,j⟩ ⟨i',j'⟩
    change (tag i, F ((q k).val j + z i)) = (tag i', F ((q k).val j' + z i')) ↔
      out i ((q k).val j) = out i' ((q k).val j')
    constructor
    · intro h
      rw [hout,hout,(Prod.mk.inj h).1,(Prod.mk.inj h).2]
    · intro h
      have hh : tag i = tag i' := by rw [← htag i j, ← htag i' j', h]
      rw [hout,hout,hh] at h
      exact Prod.ext hh (hQ (add_left_cancel h))
  change ((carried μ (q k) z).map f).H - ((carried μ (q k) 0).map f).H + μ.H tag =
    (mix μ (q k) out).H - ((q k).map F).H
  rw [h₁,h₀]
  ring
