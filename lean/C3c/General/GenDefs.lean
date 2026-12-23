module

public import C3c.General.Defs
public import C3c.Lower.Product

/-! D1–D3 and D6 over an arbitrary abelian group. `Law`, `H`, `entropy` and
`profile` are already defined in this generality. The support size `N`, the
difference map and the projection sizes were only written for integers; the
general versions below agree with them on `ℤ`. Pushing a law forward along an
injective homomorphism changes neither the profile nor the support size, so
an integer law can be read as a real law. -/

@[expose] public section
noncomputable section

namespace C3c.Law
open Finset
open scoped Classical

variable {α β δ : Type*} (μ : Law α)

/-- The pushforward of a finite law. -/
def map (f : α → β) : Law β where
  support := μ.support.image f
  mass := μ.prob f
  positive _ hb := μ.prob_pos f hb
  outside b hb := sum_eq_zero fun a ha => by
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact (hb (he ▸ mem_image_of_mem f ha)).elim
  total := μ.prob_total f

theorem prob_map (f : α → β) (g : β → δ) (d : δ) :
    (μ.map f).prob g d = μ.prob (g ∘ f) d := by
  have h := μ.avg_image f (fun b => if g b = d then 1 else 0)
  simp only [avg,mul_ite,mul_one,mul_zero,← sum_filter] at h
  exact h.symm

/-- The entropy of an observation of a pushforward. -/
theorem H_map (f : α → β) (g : β → δ) : H (μ.map f) g = H μ (g ∘ f) := by
  apply mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [H_log,H_log]
  simp only [prob_map]
  exact congrArg Neg.neg (μ.avg_image f (fun b => Real.log (μ.prob (g ∘ f) (g b)))).symm

/-- Relabelling the values of an observation injectively keeps its entropy. -/
theorem H_comp_inj (f : α → β) {g : β → δ}
    (hg : Set.InjOn g (f '' ↑μ.support)) : H μ (g ∘ f) = H μ f :=
  le_antisymm (μ.H_mono fun _ _ _ _ e => congrArg g e)
    (μ.H_mono fun _ ha _ hb e => hg (Set.mem_image_of_mem f ha) (Set.mem_image_of_mem f hb) e)

/-- Entropy is invariant under an injective pushforward. -/
theorem entropy_map {f : α → β} (hf : Set.InjOn f ↑μ.support) :
    entropy (μ.map f) = entropy μ := by
  rw [← H_id,← H_id,H_map]
  exact μ.H_comp_inj id (by simpa using hf)

end C3c.Law

namespace C3c.General
open Finset

section Defs
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- D6, the number of values of `S - 2T`. -/
def N_gen (μ : Law (G × G)) : ℕ :=
  (μ.support.image fun z => z.1 - 2 • z.2).card

/-- The difference `a - b`. -/
def diff_gen (z : G × G) : G := z.1 - z.2

/-- `A +_E kB`, the set of all `a + kb` with `(a,b) ∈ E`. -/
def restrictedSum_gen (E : Finset (G × G)) (k : ℤ) : Finset G :=
  E.image fun z => z.1 + k • z.2

/-- The largest of the four projection sizes `|A|`, `|B|`, `|A +_E B|`, `|A +_E 2B|`. -/
def size_gen (A B : Finset G) (E : Finset (G × G)) : ℕ :=
  max (max A.card B.card) (max (restrictedSum_gen E 1).card (restrictedSum_gen E 2).card)

end Defs

lemma N_gen_int (μ : Law (ℤ × ℤ)) : N_gen μ = N μ := rfl

lemma diff_gen_int : diff_gen (G := ℤ) = diff := rfl

lemma size_gen_int (A B : Finset ℤ) (E : Finset (ℤ × ℤ)) : size_gen A B E = size A B E := by
  simp only [size_gen,size,restrictedSum_gen,restrictedSum,smul_eq_mul]

/-- The projection sizes of a real graph, written out. -/
lemma size_gen_real (A B : Finset ℝ) (E : Finset (ℝ × ℝ)) :
    size_gen A B E = max (max A.card B.card)
      (max (E.image fun z => z.1 + z.2).card (E.image fun z => z.1 + 2 * z.2).card) := by
  simp [size_gen,restrictedSum_gen]

section Pushforward
variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (μ : Law (G × G))
  (φ : G →+ G') (hφ : Function.Injective φ)
include hφ

/-- The profile is invariant under pushforward along an injective homomorphism. -/
theorem profile_map : profile (μ.map (Prod.map φ φ)) = profile μ := by
  have h (F : G' × G' → G') (F' : G × G → G) (e : ∀ z, F (Prod.map φ φ z) = φ (F' z)) :
      H (μ.map (Prod.map φ φ)) F = H μ F' := by
    rw [μ.H_map,show F ∘ Prod.map φ φ = φ ∘ F' from funext e]
    exact μ.H_comp_inj F' hφ.injOn
  simp only [profile]
  rw [h Prod.fst Prod.fst (fun _ => rfl),h Prod.snd Prod.snd (fun _ => rfl),
    h (fun z => z.1 + z.2) (fun z => z.1 + z.2) (fun _ => (map_add φ _ _).symm),
    h (fun z => z.1 - z.2) (fun z => z.1 - z.2) (fun _ => (map_sub φ _ _).symm),
    h (fun z => z.1 - 2 • z.2) (fun z => z.1 - 2 • z.2) (fun _ => by simp),
    μ.entropy_map (hφ.prodMap hφ).injOn]

/-- The support size is invariant under pushforward along an injective homomorphism. -/
theorem N_gen_map [DecidableEq G] [DecidableEq G'] :
    N_gen (μ.map (Prod.map φ φ)) = N_gen μ := by
  have e : (μ.map (Prod.map φ φ)).support.image (fun z => z.1 - 2 • z.2) =
      (μ.support.image fun z => z.1 - 2 • z.2).image φ := by
    ext x
    simp [Law.map]
  unfold N_gen
  rw [e,card_image_of_injective _ hφ]

end Pushforward

end C3c.General
