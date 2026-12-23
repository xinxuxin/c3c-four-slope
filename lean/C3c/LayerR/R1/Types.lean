module

public import C3c.LayerR.R1.Data

@[expose] public section
noncomputable section
namespace C3c.LayerR.R1.Batch
open Classes Cond292.Hash Finset Real Filter Topology
open scoped Classical

variable {Ω : Type} [Fintype Ω] {p : ℕ}
  {s : Source Ω p} (B : Batch s)

lemma sum_mult : ∑ x, B.k x = B.n := by
  apply Nat.cast_injective (R := ℝ)
  simp only [Nat.cast_sum, B.mult, ← mul_sum, s.μ.total, mul_one]

/-- Count bijections from labelled occurrences to positions by first
forgetting the occurrence numbers, then ordering each letter's positions. -/
lemma multinomial_lower :
    B.n.factorial ≤ Fintype.card B.Edge * ∏ x, (B.k x).factorial := by
  let L := Σ x, Fin (B.k x)
  let C := Σ w : B.Edge, ∀ x, Fin (B.k x) ≃ {i // w.val i = x}
  let assemble : C → (L ≃ Fin B.n) := fun c =>
    (Equiv.sigmaCongrRight c.2).trans (Equiv.sigmaFiberEquiv c.1.val)
  have onto : Function.Surjective assemble := by
    intro e
    let w (i : Fin B.n) := (e.symm i).1
    let g (x : Ω) (j : Fin (B.k x)) : {i // w i = x} := ⟨e ⟨x,j⟩, by simp [w]⟩
    have hg (x) : Function.Bijective (g x) := by
      constructor
      · intro i j h
        have he := e.injective (congrArg Subtype.val h)
        exact eq_of_heq (Sigma.mk.inj he).2
      · rintro ⟨i,hi⟩
        change w i = x at hi
        subst x
        exact ⟨(e.symm i).2, Subtype.ext (e.apply_symm_apply i)⟩
    let f (x) := Equiv.ofBijective (g x) (hg x)
    have hw (x) : Fintype.card {i // w i = x} = B.k x :=
      (Fintype.card_congr (f x).symm).trans (Fintype.card_fin _)
    refine ⟨⟨⟨w,hw⟩, f⟩, ?_⟩
    ext ⟨x,j⟩
    rfl
  have hc : Fintype.card L = B.n := by simp [L, Fintype.card_sigma, B.sum_mult]
  have h := Fintype.card_le_of_surjective assemble onto
  rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hc), hc] at h
  refine h.trans_eq ?_
  unfold C
  rw [Fintype.card_sigma]
  have he (w : B.Edge) (x : Ω) :
      Fintype.card (Fin (B.k x) ≃ {i // w.val i = x}) = (B.k x).factorial := by
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (w.property x)).symm, Fintype.card_fin]
  simp [Fintype.card_pi, he]

lemma edge_pos : 0 < Fintype.card B.Edge := by
  by_contra! h
  have he := B.multinomial_lower
  rw [Nat.eq_zero_of_le_zero h, zero_mul] at he
  exact (Nat.factorial_pos _).not_ge he

/-- Telescoping the two tangent inequalities for log gives the needed
logarithmic loss without an asymptotic factorial formula. -/
lemma factorial_bounds (n : ℕ) (hn : 0 < n) :
    n * log n - n ≤ log n.factorial ∧
    log n.factorial ≤ n * log n - n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have h₁ := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (show (0:ℝ) < (n+1:ℝ)/n by positivity)) hp.le
    have h₂ := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (show (0:ℝ) < n/(n+1:ℝ) by positivity))
      (show (0:ℝ) ≤ n+1 by positivity)
    rw [log_div (by positivity) hp.ne', sub_mul (_/_) 1, div_mul_cancel₀ _ hp.ne'] at h₁
    rw [log_div hp.ne' (by positivity), sub_mul (_/_) 1, div_mul_cancel₀ _ (by positivity)] at h₂
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      log_mul (by positivity) (by positivity)]
    constructor <;> linarith

lemma joint_mass (x : Ω) : s.μ.mass (fun a => (s.S a, s.T a)) (s.S x, s.T x) = s.μ.p x := by
  have he (a) : (s.S a, s.T a) = (s.S x, s.T x) ↔ a = x := s.joint.eq_iff
  simp [Classes.Law.mass, he]

lemma joint_log : B.n * s.P.J * log 2 =
    B.n * log B.n - ∑ x, B.k x * log (B.k x) := by
  have hn : (0:ℝ) < B.n := by exact_mod_cast B.hn
  change (B.n:ℝ) * s.μ.H (fun a => (s.S a, s.T a)) * log 2 = _
  have hs : B.n * log B.n = ∑ x, (B.k x:ℝ) * log B.n := by
    rw [← sum_mul, ← Nat.cast_sum, B.sum_mult]
  rw [hs, ← sum_sub_distrib, Classes.Law.H, mul_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [joint_mass, B.mult, log_mul hn.ne' (s.μ.pos x).ne']
  unfold log₂
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  ring

lemma type_lower :
    B.n * s.P.J * log 2 - Fintype.card Ω * (1 + log B.n) ≤ log (Fintype.card B.Edge) := by
  have hn : (0:ℝ) < B.n := by exact_mod_cast B.hn
  have hp := B.edge_pos
  have he := log_le_log (show (0:ℝ) < B.n.factorial by positivity)
    (show (B.n.factorial:ℝ) ≤ (Fintype.card B.Edge:ℝ) * ∏ x, ((B.k x).factorial:ℝ)
      by exact_mod_cast B.multinomial_lower)
  rw [log_mul (by positivity) (by positivity), log_prod (by intros; positivity)] at he
  have hu : ∑ x, log (B.k x).factorial ≤
      ∑ x, ((B.k x:ℝ) * log (B.k x) - B.k x + (1 + log B.n)) := by
    apply sum_le_sum
    intro x _
    have hx : (0:ℝ) < B.k x := by rw [B.mult]; exact mul_pos hn (s.μ.pos x)
    have hk : B.k x ≤ B.n := B.sum_mult ▸ single_le_sum
      (f := B.k) (fun _ _ => Nat.zero_le _) (mem_univ x)
    linarith [(factorial_bounds (B.k x) (by exact_mod_cast hx)).2,
      log_le_log hx (by exact_mod_cast hk : (B.k x:ℝ) ≤ B.n)]
  rw [sum_add_distrib, sum_sub_distrib, ← Nat.cast_sum, B.sum_mult,
    sum_const, card_univ, nsmul_eq_mul] at hu
  rw [B.joint_log]
  linarith only [he, hu, (factorial_bounds B.n B.hn).1]

lemma sum_letters (w : B.Edge) (f : Ω → ℝ) :
    ∑ i, f (w.val i) = B.n * ∑ x, s.μ.p x * f x := by
  rw [← Fintype.sum_fiberwise w.val, mul_sum]
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ _ : {i // w.val i = x}, f x :=
      sum_congr rfl fun i _ => congrArg f i.property
    _ = _ := by simp [w.property, B.mult, mul_assoc]

/-- Disjoint words of the same probability have total mass at most one. -/
lemma count_words {α β : Type} {n : ℕ} (a : Finset α) (e : α → Fin n → β)
    (v : Finset β) (q : Fin n → β → ℝ) (u : ℝ)
    (hi : Set.InjOn e a) (hv : ∀ x ∈ a, ∀ i, e x i ∈ v)
    (hq : ∀ i y, 0 ≤ q i y) (ht : ∀ i, ∑ y ∈ v, q i y = 1)
    (hm : ∀ x ∈ a, ∏ i, q i (e x i) = exp (-u)) :
    (a.card:ℝ) ≤ exp u := by
  have h : ∑ _ ∈ a, exp (-u) ≤
      ∑ w ∈ Fintype.piFinset (fun _ : Fin n => v), ∏ i, q i (w i) := by
    apply sum_le_sum_of_injOn e hi
    · intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      exact Fintype.mem_piFinset.mpr (hv x hx)
    · exact fun x hx => (hm x hx).symm.le
    · exact fun w _ _ => prod_nonneg fun i _ => hq i _
  rw [← prod_univ_sum, sum_const, nsmul_eq_mul, exp_neg, ← div_eq_mul_inv] at h
  simpa [ht] using (div_le_iff₀ (exp_pos u)).mp h

lemma word_mass {α : Type} (f : Ω → α) (w : B.Edge) :
    ∏ i, s.μ.mass f (f (w.val i)) = exp (-(B.n * s.μ.H f * log 2)) := by
  rw [← exp_log (prod_pos fun i _ => s.μ.mass_pos f (w.val i)),
    log_prod (fun i _ => (s.μ.mass_pos f (w.val i)).ne'),
    B.sum_letters w (fun x => log (s.μ.mass f (f x)))]
  apply congrArg exp
  unfold Classes.Law.H log₂
  simp only [mul_sum, sum_mul, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  field_simp

lemma projection (f : Ω → ℤ) :
    ((univ.image (B.read f)).card:ℝ) ≤ exp (B.n * s.μ.H f * log 2) := by
  apply count_words _ id (univ.image f) (fun _ => s.μ.mass f) _ (Set.injOn_id _)
  · intro y hy i
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (mem_univ (w.val i))
  · exact fun _ => s.μ.mass_nonneg f
  · intro _
    refine Eq.trans ?_ <|
      (sum_fiberwise_of_maps_to (s := univ) (t := univ.image f) (g := f)
        (fun i h => mem_image_of_mem f h) s.μ.p).trans s.μ.total
    apply sum_congr rfl
    intro y _
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases he : f i = y <;> simp [he]
  · intro y hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact B.word_mass f w

lemma completions (f : Ω → ℤ) (w : B.Edge) :
    ((fiber (B.read f) w).card:ℝ) ≤ exp (B.n * (s.P.J - s.μ.H f) * log 2) := by
  let q := fun (i : Fin B.n) (x : Ω) =>
    (@ite ℝ (f x = f (w.val i)) (Classical.propDecidable _) (s.μ.p x) 0) / s.μ.mass f (f (w.val i))
  apply count_words _ Subtype.val univ q _ Subtype.val_injective.injOn
  · exact fun _ _ _ => mem_univ _
  · intro i x
    refine div_nonneg ?_ (s.μ.mass_pos f _).le
    split
    · exact (s.μ.pos x).le
    · exact le_rfl
  · intro i
    unfold q
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (s.μ.mass_pos f (w.val i)).ne'
  · intro y hy
    simp only [fiber, mem_filter] at hy
    have he (i) : f (y.val i) = f (w.val i) := congrFun hy.2 i
    have hm := B.word_mass (fun a => (s.S a,s.T a)) y
    simp only [joint_mass] at hm
    simp only [q, he, ↓reduceIte, prod_div_distrib, hm, B.word_mass f w, ← exp_sub]
    change exp (-(B.n * s.P.J * log 2) - -(B.n * s.μ.H f * log 2)) = _
    congr 1
    ring

end C3c.LayerR.R1.Batch
