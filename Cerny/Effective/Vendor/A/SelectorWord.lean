module

public import Cerny.SelectorWord

/-!
# Case B, Part 3.3. Uniform power compression

Modified copy of `Cerny/SelectorWord.lean`: `eventually_compression_word` becomes
`compression_word_at`, with the stage count and the two size conditions as hypotheses.
`CompressionWord` and `StronglyConnected.compression_word` are unchanged and used from the
original.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.DFA

open Cerny

universe u

variable {δ : ℝ}

/-- One size threshold for all alphabets, all θ in the indicated range
and all compression exponents j in [0,180]. -/
theorem compression_word_at {θmin : ℝ} (hδ : 0 < δ) (hmin : 0 < θmin) {n : ℕ}
    (hh : ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ (θmin / 40)) (hn : 1 ≤ n)
    (h₂ : 2 ≤ (n : ℝ) ^ (θmin / 40)) (h₈ : 8 / δ ≤ (n : ℝ) ^ (θmin / 40)) :
    ∀ (ι : Type u) (A : _root_.DFA ι (Fin n)) (R : Finset (Fin n)),
      A.StronglyConnected → δ * n ≤ (R.card : ℝ) →
      ∀ θ j : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 → 0 ≤ j → j ≤ 180 →
      ∃ d : List ι, A.CompressionWord R θ j d := by
  obtain ⟨D, hD, hc, hd⟩ := hh
  intro ι A R hconn hr θ j ht ht' hj hj'
  have hre := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    (div_le_div_of_nonneg_right ht (by norm_num : (0 : ℝ) ≤ 40))
  exact hconn.compression_word hδ hr (hmin.le.trans ht) ht' hj hj' hD hc
    (hd.trans hre) (h₂.trans hre) ((div_le_iff₀' hδ).mp (h₈.trans hre))

end Cerny.Effective.DFA
