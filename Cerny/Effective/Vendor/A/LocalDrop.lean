module

public import Cerny.LocalDrop

/-!
# Part 9. Deduction at ratios slightly above two

Modified copy of `Cerny/LocalDrop.lean`: `drop_of_exclusion` becomes `drop_at`, at one size
`n`. Its inputs are the local exclusion at `n` for the price exponent `η`, `0 < n` and
`12 ≤ n^(η/6)`; the drop exponent is `ρ = η/6` as in the original. `input_of_small_drop` is
used from the original.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Local

open Cerny Cerny.Local

universe u

theorem drop_at {α β η : ℝ} {n : ℕ}
    (hx : ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P U : ℝ) (w : List ι),
      A.LocalInput α β η P U w → False)
    (hn' : 0 < n) (hbig : 12 ≤ (n : ℝ) ^ (η / 6)) :
    ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
      A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
      ∀ s H : ℝ, (n : ℝ) ^ (2 - η / 6) ≤ H → 0 ≤ s → s ≤ (n : ℝ) ^ (2 + η / 6) →
        (2 + (n : ℝ) ^ (-(η / 6))) * s ≤ H → α * n ≤ (A.minRank ⌊H⌋₊ : ℝ) →
        (n : ℝ) ^ (η / 6) < (A.minRank ⌊s⌋₊ : ℝ) - A.minRank ⌊H⌋₊ := by
  intro ι _ A hc hs hclasses s H hH h₀ h₁ hgap hd
  by_contra! hsmall
  obtain ⟨P, U, w, hw⟩ := input_of_small_drop (η := η)
    hc hs hclasses (Nat.cast_pos.mpr hn') (by ring)
    hbig hH h₀ h₁ hgap hd hsmall
  exact hx ι A P U w hw

end Cerny.Effective.Local
