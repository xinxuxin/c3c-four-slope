module

public import C3c.LayerR.R2.Integer

@[expose] public section

noncomputable section
namespace C3c.LayerR.R2
open C3c.Classes Filter Topology Real
open scoped Classical

variable {X Y W G V Ω : Type} [AddCommGroup W] [AddCommGroup G] [AddCommGroup V] [Fintype Ω]


open Lattice

variable {m : ℕ}

lemma cube_size (m r k : ℕ) :
    ((cube m (r*(k+1))).card : ℝ) ≤ (2*(r:ℝ)+1)^m * K k ^ m := by
  rw [cube_card, ← mul_pow]
  unfold K
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  linarith [Nat.cast_nonneg (α := ℝ) k]

-- Use the equality chosen in Sample.supp and Boxes.
local instance (priority := high) : DecidableEq (Pair m) := fun _ _ => Classical.propDecidable _
local instance (priority := high) : DecidableEq (Vec m) := fun _ _ => Classical.propDecidable _

lemma Cutoff.cover (g : Cutoff m) (D : Finset (Pair m)) :
    ∃ r : ℕ, ∀ k, ∀ z ∈ D, ∀ x ∈ (g.grid ⊤ k).supp, x + z ∈ square m (r*(k+1)) := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp D.finite_toSet.isBounded
  obtain ⟨n,hn⟩ := exists_nat_gt R
  obtain ⟨r,hr⟩ := g.radius
  refine ⟨r+n, fun k z hz x hx => ?_⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  change i.val + z ∈ square m _
  rw [square_mem]
  push_cast
  have hx' := hr k i.val (g.mem_atoms.mp i.property).2
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add hx' ((hR z hz).trans (hn.le.trans
    (le_mul_of_one_le_right (by positivity) (by simp))))

/-- The five primitive rows of the paper. -/
inductive Row | s | t | plus | minus | target

namespace Row

def form (a : Row) {A : Type} [AddCommGroup A] : A × A →+ A :=
  match a with
  | .s => S
  | .t => T
  | .plus => S + T
  | .minus => S - T
  | .target => S - 2 • T

def other (a : Row) {A : Type} (x : A × A) : A :=
  match a with
  | .t => x.1
  | _ => x.2

lemma onto (a : Row) {A : Type} [AddCommGroup A] :
    Function.Surjective (a.form : A × A →+ A) := by
  intro x
  cases a
  · exact ⟨(x,0),rfl⟩
  · exact ⟨(0,x),rfl⟩
  · exact ⟨(x,0),add_zero _⟩
  · exact ⟨(x,0),sub_zero _⟩
  · exact ⟨(x,0),show x - 2 • (0 : A) = x by simp⟩

lemma recover (a : Row) {A : Type} [AddCommGroup A] {x y : A × A}
    (h : a.form x = a.form y) (ho : a.other x = a.other y) : x = y := by
  cases a
  · exact Prod.ext h ho
  · exact Prod.ext ho h
  · change x.1 + x.2 = y.1 + y.2 at h
    change x.2 = y.2 at ho
    rw [ho] at h
    exact Prod.ext (add_right_cancel h) ho
  · change x.1 - x.2 = y.1 - y.2 at h
    change x.2 = y.2 at ho
    rw [ho] at h
    exact Prod.ext (sub_left_inj.mp h) ho
  · change x.1 - 2 • x.2 = y.1 - 2 • y.2 at h
    change x.2 = y.2 at ho
    rw [ho] at h
    exact Prod.ext (sub_left_inj.mp h) ho

lemma size (a : Row) {x : Pair m} {n : ℕ} (hx : x ∈ square m n) :
    a.form x ∈ cube m (3*n) := by
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hx
  have ha := cube_mem.mp h1
  have hb := cube_mem.mp h2
  rw [cube_mem]
  push_cast
  cases a
  · change ‖x.1‖ ≤ _
    linarith
  · change ‖x.2‖ ≤ _
    linarith
  · exact (norm_add_le x.1 x.2).trans (by linarith)
  · exact (norm_sub_le x.1 x.2).trans (by linarith)
  · change ‖x.1 - (2 : ℕ) • x.2‖ ≤ _
    have ht : ‖2 • x.2‖ ≤ (2:ℝ) * ‖x.2‖ := by
      simpa using (norm_nsmul_le (n := 2) (a := x.2))
    refine (norm_sub_le _ _).trans ?_
    linarith only [ha,hb,ht]

lemma boxes (a : Row) (g : Cutoff m) :
    Boxes (g.grid ⊤) a.form (fun k => K k ^ (2*m)) (fun k => K k ^ m) := by
  intro D
  obtain ⟨r,hr⟩ := g.cover D
  let C := (2*((3*r:ℕ) : ℝ)+1)^m
  refine ⟨C, by unfold C; positivity, Eventually.of_forall fun k =>
    ⟨square m (r*(k+1)), hr k, ?_, ?_⟩⟩
  · have h : (square m (r*(k+1))).image a.form ⊆ cube m (3*r*(k+1)) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      rw [mul_assoc]
      exact a.size hx
    exact (Nat.cast_le.mpr (Finset.card_le_card h)).trans (cube_size _ _ _)
  · intro y
    have h : ((square m (r*(k+1))).filter fun x => a.form x = y).card ≤
        (cube m (r*(k+1))).card := by
      apply Finset.card_le_card_of_injOn a.other
      · intro x hx
        obtain ⟨h1,h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
        cases a <;> first | exact h2 | exact h1
      · intro x hx z hz he
        exact a.recover ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hz).2.symm) he
    have hC : (2*(r:ℝ)+1)^m ≤ C := by
      unfold C
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r]) _
    have hk := K_pos k
    dsimp only
    rw [two_mul m, pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h).trans
      ((cube_size _ _ _).trans (mul_le_mul_of_nonneg_right hC (by positivity)))) (by positivity)

end Row

lemma Cutoff.joint_boxes (g : Cutoff m) :
    Boxes (g.grid ⊤) (AddMonoidHom.id _) (fun k => K k ^ (2*m)) (fun k => K k ^ (2*m)) := by
  intro D
  obtain ⟨r,hr⟩ := g.cover D
  let C := (2*(r:ℝ)+1)^m
  refine ⟨C*C+1, by unfold C; positivity, Eventually.of_forall fun k =>
    ⟨square m (r*(k+1)), hr k, ?_, ?_⟩⟩
  · have hk := K_pos k
    refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    dsimp only
    rw [square, Finset.card_product, Nat.cast_mul, two_mul m, pow_add]
    have hc := cube_size m r k
    exact (mul_self_le_mul_self (by positivity) hc).trans (by
      unfold C; rw [add_mul, mul_mul_mul_comm]; exact le_add_of_nonneg_right (by positivity))
  · intro y
    have hone : ((square m (r*(k+1))).filter fun x => (AddMonoidHom.id _) x = y) ⊆ {y} :=
      fun _ hx => Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
    have hlu : (((square m (r*(k+1))).filter fun x => (AddMonoidHom.id _) x = y).card : ℝ) ≤ 1 := by
      simpa using (Nat.cast_le.mpr (Finset.card_le_card hone) : (_:ℝ) ≤ _)
    have hk := K_pos k
    have hc : 1 ≤ C*C+1 := le_add_of_nonneg_left (mul_self_nonneg _)
    exact mul_le_mul_of_nonneg_right (hlu.trans hc)
      (by positivity)

end C3c.LayerR.R2
