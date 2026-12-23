module

public import C3c.Classes.BinomialBounds
public import C3c.Classes.Limits

/-! The finite rectangular part of Theorem 1.3(b)(ii). Entropies are in bits. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.R4
open C3c.Classes C3c.Classes.FiniteNoise

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B] {m K : ℕ}

def independent (μ : Law A) (ν : Law B) : Law (A × B) where
  p x := μ.p x.1 * ν.p x.2
  pos x := mul_pos (μ.pos _) (ν.pos _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, μ.total, ν.total]

def copies (m : ℕ) (μ : Law A) : Law (Fin m → A) where
  p x := ∏ i, μ.p (x i)
  pos x := Finset.prod_pos fun _ _ => μ.pos _
  total := by rw [← Fintype.sum_pow, μ.total, one_pow]

abbrev Pair (K : ℕ) := Fin (K+1) × Fin (K+1)
abbrev Residue (q : Fin m → ℕ) := (i : Fin m) → ZMod (q i)

def noise (K : ℕ) := independent (binom K) (binom K)

def axis (q : Fin m → ℕ) (X : Ω → Residue q) (f : Pair K → Fin (K+1))
    (x : Ω × (Fin m → Pair K)) (i : Fin m) : ℤ :=
  ((X x.1 i).val : ℤ) + (q i : ℤ) * (f (x.2 i)).val

variable (μ : Law Ω) (q : Fin m → ℕ) (S T : Ω → Residue q)

/-- D7 with independent binomial noises on both axes and in every coordinate. -/
def rectangular (K : ℕ) : Profile :=
  profile (independent μ (copies m (noise K))) (axis q S Prod.fst) (axis q T Prod.snd)

structure Increments (P Q : Profile) (m K : ℕ) : Prop where
  s : Q.s = P.s + m * (binom K).H id
  t : Q.t = P.t + m * (binom K).H id
  joint : Q.J = P.J + m * (2 * (binom K).H id)
  plus : P.plus + m * (binom (2*K)).H id ≤ Q.plus
  minus : P.minus + m * (binom (2*K)).H id ≤ Q.minus
  target : Q.D ≤ P.D + m * G (5*(K/4 : ℝ)+1+1/12)

def combine (P Q : Profile) : Profile :=
  ⟨P.s+Q.s, P.t+Q.t, P.plus+Q.plus, P.minus+Q.minus, P.D+Q.D, P.J+Q.J⟩

/-- Independent blocks before the common type restriction. The real index is
total residue allocation minus total noise dimension, pooled across blocks. -/
inductive Mixed : Profile → ℝ → Prop
  | finite {Ω : Type} [Fintype Ω] (μ : Law Ω) {m K : ℕ} (q : Fin m → ℕ)
      [∀ i, NeZero (q i)] (S T : Ω → Residue q) {k : ℝ}
      (hm : 1 ≤ m) (he : Even K) (hk : 2^20 ≤ K) (h : Blocks μ S T k) :
      Mixed (rectangular μ q S T K) (k-m)
  | broad {Ω A : Type} [Fintype Ω] [AddCommGroup A] [Fintype A]
      (μ : Law Ω) (S T : Ω → A) {m : ℕ} {k u v : ℝ}
      (hm : 1 ≤ m) (hd : u^2 + v^2 < 1) (h : Blocks μ S T k) :
      Mixed (lift (profile μ S T) m u v) (k-m)
  | append {P Q : Profile} {a b : ℝ} (left : Mixed P a) (right : Mixed Q b) :
      Mixed (combine P Q) (a+b)

end C3c.LayerR.R4
