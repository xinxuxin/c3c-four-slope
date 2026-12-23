module

public import C3c.LayerR.R1.Data
public import Mathlib.Data.Nat.Prime.Infinite

/-! Choices of a maximizing test, a fixed prime and matrix heights for
a finite pair law given by its positive support and common denominator. -/

@[expose] public section
noncomputable section
namespace C3c.LayerR.R1
open Classes Cond292.Hash Finset Real Filter Topology
open scoped Classical

variable {Ω : Type} [Fintype Ω]

lemma maximizing_test (μ : Classes.Law Ω) (S T : Ω → ℤ) :
    ∃ t : Fin 4, μ.H (![S,T,S+T,S-T] t) = (profile μ S T).M := by
  unfold Profile.M profile
  dsimp only
  rcases le_total (max (μ.H S) (μ.H T)) (max (μ.H (S+T)) (μ.H (S-T))) with h|h
  · rw [max_eq_right h]
    rcases le_total (μ.H (S+T)) (μ.H (S-T)) with h'|h'
    · exact ⟨3, (max_eq_right h').symm⟩
    · exact ⟨2, (max_eq_left h').symm⟩
  · rw [max_eq_left h]
    rcases le_total (μ.H S) (μ.H T) with h'|h'
    · exact ⟨1, (max_eq_right h').symm⟩
    · exact ⟨0, (max_eq_left h').symm⟩

lemma source_of_law (μ : Classes.Law Ω) (S T : Ω → ℤ)
    (hj : Function.Injective fun x => (S x,T x)) :
    ∃ p : ℕ, p.Prime ∧ ∃ s : Source Ω p, s.μ = μ ∧ s.S = S ∧ s.T = T := by
  let F := [S,T,S+T,S-T,S-2 • T]
  let m (f : Ω → ℤ) := univ.sup fun i => univ.sup fun j => (f i - f j).natAbs
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (F.toFinset.sup m + 1)
  have : Fact p.Prime := ⟨prime⟩
  obtain ⟨t,ht⟩ := maximizing_test μ S T
  refine ⟨p,prime,⟨μ,S,T,hj,t,ht,?_⟩,rfl,rfl,rfl⟩
  intro f hf i j he
  have hd : (p:ℤ) ∣ f i - f j :=
    (CharP.intCast_eq_zero_iff (ZMod p) p _).mp (by rw [Int.cast_sub,he,sub_self])
  have h₁ : (f i-f j).natAbs ≤ m f :=
    le_trans (le_sup (f := fun k => (f i - f k).natAbs) (mem_univ j))
      (le_sup (f := fun l => univ.sup fun k => (f l - f k).natAbs) (mem_univ i))
  have h₂ : m f ≤ F.toFinset.sup m := le_sup (f := m) (List.mem_toFinset.mpr hf)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by simpa using (lt_of_le_of_lt (h₁.trans h₂) (show F.toFinset.sup m < p from hp))))

variable {p : ℕ} [Fact p.Prime] {s : Source Ω p}

/-- The cardinality convention for Q agrees with the row count in §3. -/
lemma Batch.length_eq (B : Batch s) : B.length = B.rows * log₂ p / B.n := by
  simp [Batch.length, Batch.Q, Tag, ZMod.card, log₂, log_pow, mul_div_assoc]

/-- Take lengths along all positive multiples of the denominator. -/
def batches (s : Source Ω p) (m : ℕ) (hm : 0 < m) (k : Ω → ℕ)
    (hk : ∀ x, (k x:ℝ) = m * s.μ.p x) (b : ℝ) (i : ℕ) : Batch s where
  n := (i+1)*m
  hn := by positivity
  k x := (i+1)*k x
  mult x := by simp [hk, mul_assoc]
  rows := ⌈(((i:ℝ)+1)*m*b) / log₂ p⌉₊

variable (m : ℕ) (hm : 0 < m) (k : Ω → ℕ) (hk : ∀ x, (k x:ℝ) = m * s.μ.p x)
  (b : ℝ)

omit [Fact p.Prime] in
lemma batches_diverge :
    Tendsto (fun i => ((batches s m hm k hk b i).n:ℝ)) atTop atTop := by
  simp only [batches, Nat.cast_mul]
  exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
    (by exact_mod_cast hm : (0:ℝ) < m)

lemma batches_length (hb : 0 ≤ b) :
    Tendsto (fun i => (batches s m hm k hk b i).length) atTop (𝓝 b) := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hl : 0 < log₂ p := div_pos (log_pos hp) (log_pos (by norm_num))
  have hu := (tendsto_const_nhds (x := log₂ p)).div_atTop (batches_diverge m hm k hk b)
  have h' : Tendsto (fun i => b + log₂ p / (batches s m hm k hk b i).n)
      atTop (𝓝 b) := by simpa using hu.const_add b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
  · intro i
    let A := batches s m hm k hk b i
    dsimp only
    rw [Batch.length_eq]
    apply (le_div_iff₀ (by exact_mod_cast A.hn : (0:ℝ) < A.n)).mpr
    rw [mul_comm]
    apply (div_le_iff₀ hl).mp
    simp only [A, batches, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact Nat.le_ceil ((((i:ℝ)+1)*m*b) / log₂ p)
  · intro i
    let A := batches s m hm k hk b i
    have hn : (0:ℝ) < A.n := by exact_mod_cast A.hn
    have hr : (A.rows:ℝ) ≤ (A.n:ℝ)*b / log₂ p + 1 := by
      simp only [A,batches,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    dsimp only
    rw [Batch.length_eq]
    apply (div_le_iff₀ hn).mpr
    refine (mul_le_mul_of_nonneg_right hr hl.le).trans ?_
    change _ ≤ (b + log₂ p / A.n) * A.n
    rw [add_mul, add_mul, div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hl.ne']
    exact le_of_eq (by ring)

end C3c.LayerR.R1
