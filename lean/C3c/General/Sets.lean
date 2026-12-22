module

public import C3c.General.Deficit
public import C3c.Lower.Corollary

@[expose] public section
noncomputable section
namespace C3c.General
open Finset Real

def target (i : ℤ × ℤ) := i.1 - 2 • i.2

/-- Choose one edge per difference, then record it as (S,T)=(X+Y,Y). -/
lemma representatives (G : Finset (ℤ × ℤ)) :
    ∃ R : Finset (ℤ × ℤ), R.image target = G.image diff ∧
      Set.InjOn target ↑R ∧ ∀ i ∈ R, (i.1-i.2,i.2) ∈ G := by
  let D := G.image diff
  have ex (d : D) : ∃ z ∈ G, diff z = d.val := mem_image.mp d.property
  choose z hz he using ex
  let f := fun d : D => ((z d).1 + (z d).2, (z d).2)
  have hf (d : D) : target (f d) = d.val := by
    rw [← he d]
    simp only [target,f,diff,two_nsmul]
    omega
  refine ⟨univ.image f,?_,?_,?_⟩
  · ext d
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      rw [hf]
      exact mem_image.mp i.property
    · intro h
      let i : D := ⟨d,mem_image.mpr h⟩
      exact ⟨f i,⟨i,rfl⟩,hf i⟩
  · intro x hx y hy e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [hf,hf] at e
    exact congrArg f (Subtype.ext e)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simpa [f] using hz i

lemma representative_max (A B : Finset ℤ) (G R : Finset (ℤ × ℤ))
    (hG : G ⊆ A ×ˢ B) (hr : R.Nonempty) (hs : ∀ i ∈ R, (i.1-i.2,i.2) ∈ G) :
    (profile (Lower.uniform R hr)).M ≤ log₂ (size A B G) := by
  simp only [Profile.M,profile,max_le_iff]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · apply Law.H_le_log _ (s := restrictedSum G 1) _ (le_max_of_le_right (le_max_left _ _))
    exact fun i hi => mem_image.mpr ⟨_,hs i hi,by simp⟩
  · apply Law.H_le_log _ (s := B) _ (le_max_of_le_left (le_max_right _ _))
    exact fun i hi => (mem_product.mp (hG (hs i hi))).2
  · apply Law.H_le_log _ (s := restrictedSum G 2) _ (le_max_of_le_right (le_max_right _ _))
    exact fun i hi => mem_image.mpr ⟨_,hs i hi,by dsimp; ring⟩
  · apply Law.H_le_log _ (s := A) _ (le_max_of_le_left (le_max_left _ _))
    exact fun i hi => (mem_product.mp (hG (hs i hi))).1

lemma set_exponent {n K : ℕ} (hn : 2 ≤ n) (hk : 0 < K)
    (h : (4 + ε n)*log₂ n ≤ 7*log₂ K) :
    (n : ℝ) ≤ (2:ℝ)^(-(1:ℝ)/500000) * (K:ℝ)^((7:ℝ)/4) := by
  have hp : (0:ℝ) < K := by exact_mod_cast hk
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := log_two_pos.trans_le (log_card hn)
  have hε : ε n * log n = log 2 / 125000 := by rw [epsilon_eq]; field_simp
  rw [← log_le_log_iff hn' (by positivity),log_mul (by positivity) (by positivity),
    log_rpow (by norm_num),log_rpow hp]
  unfold log₂ at h
  rw [← mul_div_assoc,← mul_div_assoc] at h
  have hh := (div_le_div_iff_of_pos_right log_two_pos).mp h
  linarith only [hh,hε]

end C3c.General
