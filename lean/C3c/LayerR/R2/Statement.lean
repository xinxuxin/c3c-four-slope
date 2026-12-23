module

public import C3c.LayerR.R2.Mixture
public import C3c.LayerR.R2.Bounds

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology
open scoped Classical

variable {W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]

/-- Actual output entropy minus the full-grid noise entropy. F can also be
the identity for the joint. Q is the diagonal multiplication by the moduli. -/
theorem coset_limit (Λ : AddSubgroup W) (hΛ : 0 < Λ.index)
    (F : W →+ G) (hF : Function.Surjective F)
    (Q : G →+ V) (hQ : Function.Injective Q) (μ : Law Ω) (R : Ω → V)
    {p q : ℕ → Sample W} {u s : ℕ → ℝ} (hm : Mesh Λ p q u)
    (hs : ∀ᶠ k in atTop, 0 < s k) (hb : Boxes p F u s) :
    Tendsto (fun k => (mix μ (q k) (fun i x => R i + Q (F x))).H - ((p k).map F).H)
      atTop (𝓝 (μ.H (residue (Λ.map F) Q R) - Lattice.bits (Λ.map F))) := by
  let : Finite (W ⧸ Λ) := Nat.finite_of_card_ne_zero hΛ.ne'
  let := Fintype.ofFinite (W ⧸ Λ)
  let ν := uniform (W ⧸ Λ)
  let X := fun c => F (rep Λ c)
  have hv : ν.H (residue (Λ.map F) (AddMonoidHom.id G) X) = Lattice.bits (Λ.map F) := by
    refine Eq.trans (ν.equiv ?_) (uniform_tag Λ F hF)
    intro i j
    simp only [residue, X, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem,
      AddSubgroup.map_id]
  have ht := mixture_limit Λ hΛ F (AddMonoidHom.id G) Function.injective_id ν X hm hs hb
  rw [hv] at ht
  have he : Tendsto (fun k => ((spread Λ (q k)).map F).H - ((q k).map F).H)
      atTop (𝓝 (Lattice.bits (Λ.map F))) := by
    apply ht.congr'
    filter_upwards with k
    simp [spread, mix, Sample.map, Sample.H, Function.comp_def, map_add, ν, X]
    rfl
  have h := (mixture_limit Λ hΛ F Q hQ μ R hm hs hb).sub (he.add (hm.spread_entropy hs hb))
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with k
  ring

end C3c.LayerR.R2
