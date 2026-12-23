module

public import C3c.LayerR.Assembly.Construction

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 Filter Topology
open scoped Classical

lemma Restricted.typeRate {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
    {s : R1.Source ι p} {x : ℝ} (h : Restricted s x) : TypeRate s.P x := by
  obtain ⟨A,b,δ,d,r,hb,hδ,hn,hl,hc,hm,hq,hr⟩ := h
  refine R1.typeRate A hn hl d r ?_ hb hδ hm hq hr
  rcases hc with ⟨c,hc⟩ | hc
  · intro η hη
    filter_upwards [hc, R1.eventual_counts A hn hl c η hη] with i hi h
    exact h _ hi
  · exact hc

lemma push_H {Ω I A : Type} [Fintype Ω] [Fintype I] {ν : Law Ω} {μ : Law I}
    {e : Ω → I} (he : ∀ i, μ.p i = ν.mass e i) (X : I → A) :
    μ.H X = ν.H (X ∘ e) := by
  have hm (a : A) : μ.mass X a = ν.mass (X ∘ e) a := by
    simpa only [Law.mass, he, mul_ite, mul_one, mul_zero, Function.comp_apply]
      using ν.mass_sum e (fun i => if X i = a then 1 else 0)
  unfold Law.H
  simp_rw [he, hm]
  exact ν.mass_sum e (fun i => -log₂ (ν.mass (X ∘ e) (X i)))

lemma Encoded.typeRate {t : Table} {ν : Law t.Ω} {x : ℝ} (h : Encoded t ν x) :
    TypeRate (profile ν t.S t.T) x := by
  obtain ⟨I,fin,p,hp,s,e,he,hf,hr⟩ := h
  have row (a : Row) : s.μ.H (fun i => a.form (s.S i,s.T i)) =
      ν.H (fun i => a.form (t.S i,t.T i)) :=
    (push_H he _).trans (ν.equiv (hf a))
  have joint : s.μ.H (fun i => (s.S i,s.T i)) = ν.H (fun i => (t.S i,t.T i)) := by
    rw [push_H he]
    exact ν.equiv fun i j => Prod.mk.injEq .. |>.to_iff |>.trans
      (((hf .s i j).and (hf .t i j)).trans (Prod.mk.injEq ..).to_iff.symm)
  have hP : s.P = profile ν t.S t.T := by
    unfold R1.Source.P profile
    rw [joint]
    congr 1
    · exact row .s
    · exact row .t
    · exact row .plus
    · exact row .minus
    · exact row .target
  rw [← hP]
  exact hr.typeRate

lemma FiniteRate.limit {t : Table} {r : ℝ} (h : FiniteRate t r) :
    LimitingRate t.P r := by
  obtain ⟨ν,x,hν,hx,hr⟩ := h
  have cont {A : Type} (X : t.Ω → A) :
      Tendsto (fun j => (ν j).H X) atTop (𝓝 (t.μ.H X)) := by
    apply tendsto_finsetSum
    intro i _
    have hm : Tendsto (fun j => (ν j).mass X (X i)) atTop (𝓝 (t.μ.mass X (X i))) := by
      apply tendsto_finsetSum
      intro l _
      by_cases e : X l = X i
      · simpa only [ite_eq_left e] using (show Tendsto (fun j => (ν j).p l) atTop
          (𝓝 (t.μ.p l)) from hν l)
      · simp only [ite_eq_right e]
        exact tendsto_const_nhds
    exact (hν i).mul (((hm.log (t.μ.mass_pos X i).ne').div_const _).neg)
  have hm := ((cont t.S).max (cont t.T)).max ((cont (t.S+t.T)).max (cont (t.S-t.T)))
  exact LimitingRate.limit (fun j => profile (ν j) t.S t.T) x
    (fun j => .cell (hx j).typeRate)
    ((cont (fun i => t.S i - 2 • t.T i)).sub hm)
    ((cont (fun i => (t.S i,t.T i))).sub (hm.const_mul 2)) hr

/-- R1 supplies the count condition in Restricted for the common random
matrix and occupancy-weighted draw. A single choice works for all tolerances
and is made before choosing the retained subsets. -/
theorem sampling {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
    {s : R1.Source ι p} (A : ℕ → R1.Batch s) {b : ℝ} (hb : 0 ≤ b)
    (hn : Tendsto (fun i => ((A i).n : ℝ)) atTop atTop)
    (hl : Tendsto (fun i => (A i).length) atTop (𝓝 b)) :
    (∀ η : ℝ, 0 < η → Tendsto (fun i => (A i).failure b η) atTop (𝓝 0)) ∧
    ∃ d : ∀ i, (A i).Draw, (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, (A i).passes b η (d i)) ∧
      ∀ (r : ∀ i, (A i).Keep (d i)) (δ x : ℝ), 0 < δ →
        (∀ᶠ i in atTop, δ ≤ ((A i).cell (d i) (r i)).test) →
        Tendsto (fun i => log₂ ((A i).slice (d i)).card / (A i).n -
          ((A i).cell (d i) (r i)).R) atTop (𝓝 0) →
        Tendsto (fun i => ((A i).cell (d i) (r i)).out /
          ((A i).cell (d i) (r i)).test) atTop (𝓝 x) → Restricted s x := by
  obtain ⟨d,hd⟩ := R1.sample A hn hl
  exact ⟨R1.high_probability A hn hl,d,hd,fun r δ x hδ hm hq hr =>
    ⟨A,b,δ,d,r,hb,hδ,hn,hl,.inr hd,hm,hq,hr⟩⟩

end C3c.LayerR.Assembly
