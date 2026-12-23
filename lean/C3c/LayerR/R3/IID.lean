module

public import C3c.LayerR.R3.Covariance
import Mathlib.Tactic.FinCases

/-! The D7 specialization. Put the same two-by-two covariance on each
coordinate, in the order with all S entries before all T entries. -/

@[expose] public section

noncomputable section
namespace C3c.LayerR.R3
open C3c.Classes Matrix
open scoped Kronecker

def sideIndex (m : ℕ) : Fin m ⊕ Fin m ≃ Fin 2 × Fin m where
  toFun := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  invFun := fun (a,i) => if a = 0 then .inl i else .inr i
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨a,i⟩; fin_cases a <;> rfl

def iidCov (m : ℕ) (u v : ℝ) : Covariance m :=
  (!![1+u, -v; -v, 1-u] ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)).submatrix
    (sideIndex m) (sideIndex m)

lemma iid_posDef (m : ℕ) {u v : ℝ} (hd : u^2 + v^2 < 1) : (iidCov m u v).PosDef := by
  have hp : (0:ℝ) < 1+u := by nlinarith [sq_nonneg (u+1)]
  have h : (!![1+u, -v; -v, 1-u] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    intro x hx
    apply pos_of_mul_pos_right _ hp.le
    have he : 0 < ((1+u)*x 0-v*x 1)^2 + (1-u^2-v^2)*(x 1)^2 := by
      by_cases h₁ : x 1 = 0
      · have h₀ : x 0 ≠ 0 := fun hz => hx (by ext i; fin_cases i <;> assumption)
        simpa [h₁] using sq_pos_of_ne_zero (mul_ne_zero hp.ne' h₀)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos (by linarith only [hd]) (sq_pos_of_ne_zero h₁))
    apply he.trans_eq
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  exact (h.kronecker PosDef.one).submatrix (sideIndex m).injective

lemma iid_det (m : ℕ) (u v : ℝ) : (iidCov m u v).det = (1-u^2-v^2)^m := by
  rw [iidCov, det_submatrix_equiv_self, det_kronecker]
  simp [det_fin_two]
  ring_nf

lemma iid_form (m : ℕ) (u v x y : ℝ) :
    (formCov (iidCov m u v) x y).det =
      (x*x*(1+u) - 2*x*y*v + y*y*(1-u))^m := by
  have he : formCov (iidCov m u v) x y =
      (x*x*(1+u) - 2*x*y*v + y*y*(1-u)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    simp [formCov, iidCov, sideIndex]
    ring
  rw [he, det_smul, det_one, mul_one, Fintype.card_fin]

lemma iid_profile (m : ℕ) (u v : ℝ) :
    vectorGaussian (iidCov m u v) =
      let Q := gaussian u v
      ⟨m*Q.s, m*Q.t, m*Q.plus, m*Q.minus, m*Q.D, m*Q.J⟩ := by
  simp only [vectorGaussian, iid_form, iid_det, gaussian, log₂, Real.log_pow]
  congr 1 <;> ring_nf

end C3c.LayerR.R3
