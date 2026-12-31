module

public import Cerny.LocalInput

/-!
# Part 9. Local comparisons and the rank-drop statement

Modified copy of `Cerny/LocalInput.lean`: `exclusion_of_bounds` becomes `exclusion_at`, at one
size `n` and one price exponent `η`. Its inputs are the conclusions of the phase and
correction halves at this `n` and `η`, with the correction cutoff `θ₀` at most the phase
cutoff `θmin` (his `min θmin (1/100000)`). `LocalInput` and the statements are used from the
original.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Local

universe u

theorem exclusion_at {α β η θmin θ₀ : ℝ} {n : ℕ} (hθ : θ₀ ≤ θmin)
    (ha : ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P U : ℝ) (w : List ι),
      A.LocalInput α β η P U w → ∃ θ : ℝ, θmin ≤ θ ∧ θ < 1 / 100000 ∧ A.LowGrowthAt θ)
    (hb : ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P U : ℝ) (w : List ι),
      A.LocalInput α β η P U w →
      ∀ θ : ℝ, θ₀ ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ → False) :
    ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P U : ℝ) (w : List ι),
      A.LocalInput α β η P U w → False := by
  intro ι _ A P U w h
  obtain ⟨θ, ht, ht', hg⟩ := ha ι A P U w h
  exact hb ι A P U w h θ (hθ.trans ht) ht'.le hg

end Cerny.Effective.Local
