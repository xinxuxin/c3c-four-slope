module

public import C3c.LayerR.Assembly.Restriction

/-! Pass the type-rate bound through centred profiles and independent
products. This is an internal consequence of the concrete construction. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.Assembly
open Classes R2 Filter Topology

variable {F G : Family} {P Q : Profile} {p q : ℕ → Profile} {a b : ℕ → ℝ}

/-- The two stages of D8 after the fixed finite law. -/
def Realizes (F : Family) (P : Profile) : Prop :=
  ∃ (N : ℕ → Profile) (d : ℕ → ℕ → ℝ) (c : ℕ → ℝ),
    (∀ i, Differences (fun j => (F i j).P) (shift ∘ d i) (N i)) ∧
    Differences N (shift ∘ c) P

lemma sublimit (h : Differences p (shift ∘ a) P) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {x : ℕ → ℝ} {r : ℝ} (hx : ∀ j, LimitingRate (p (k j)) (x j))
    (hr : Tendsto x atTop (𝓝 r)) : LimitingRate P r := by
  have h' : Differences (p ∘ k) (shift ∘ (a ∘ k)) P :=
    ⟨h.s.comp hk,h.t.comp hk,h.plus.comp hk,h.minus.comp hk,h.D.comp hk,h.J.comp hk⟩
  exact h'.pass hx hr

lemma Realizes.limit (h : Realizes F P) {r : ℝ} (hr : BroadRate F r) :
    LimitingRate P r := by
  obtain ⟨N,d,c,hN,hP⟩ := h
  obtain ⟨n,k,x,y,hn,hk,hx,hy,hr⟩ := hr
  exact sublimit hP hn (fun i =>
    sublimit (hN (n i)) (hk i) (fun j => (hx i j).limit) (hy i)) hr

lemma Realizes.parent (h : Realizes F P) {r : ℝ} (hr : BroadRate F r)
    (hd : P.M < P.D) (hj : P.J < 2*P.M) : r ≤ P.rate :=
  (h.limit hr).parent hd hj

lemma add_limits (hp : Differences p (shift ∘ a) P) (hq : Differences q (shift ∘ b) Q) :
    Differences (fun i => R2.add (p i) (q i)) (shift ∘ (a + b)) (R2.add P Q) := by
  refine ⟨(hp.s.add hq.s).congr' ?_, (hp.t.add hq.t).congr' ?_,
    (hp.plus.add hq.plus).congr' ?_, (hp.minus.add hq.minus).congr' ?_,
    (hp.D.add hq.D).congr' ?_, (hp.J.add hq.J).congr' ?_⟩
  all_goals
    filter_upwards with i
    simp only [Function.comp_apply,Pi.add_apply,shift,R2.add]
    ring

lemma fixed_limit (P : Profile) :
    Differences (fun _ => P) (shift ∘ fun _ => 0) P := by
  constructor <;> simp [shift]

lemma Realizes.fixed (t : Table) : Realizes (fun _ _ => t) t.P :=
  ⟨fun _ => t.P,fun _ _ => 0,fun _ => 0,fun _ => fixed_limit _,fixed_limit _⟩

lemma tensor_profile (t u : Table) : (t.tensor u).P = R2.add t.P u.P :=
  R4.independent_profile t.μ u.μ t.S t.T u.S u.T

lemma Realizes.tensor (h : Realizes F P) (h' : Realizes G Q) :
    Realizes (fun i j => (F i j).tensor (G i j)) (R2.add P Q) := by
  obtain ⟨N,d,c,hN,hP⟩ := h
  obtain ⟨M,e,f,hM,hQ⟩ := h'
  refine ⟨fun i => R2.add (N i) (M i), d+e, c+f, fun i => ?_, add_limits hP hQ⟩
  simp_rw [tensor_profile]
  exact add_limits (hN i) (hM i)

end C3c.LayerR.Assembly
