module

public import Cerny.SelectorScale

/-!
# Case B, Part 3.3. Arithmetic of the compression length and gain

Modified copy of `Cerny/SelectorScale.lean`: `eventually_compression_stages` becomes
`compression_stages_at`, with the iteration index and the size condition as hypotheses.
`compression_parameters` is unchanged and used from the original.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Selector

open Cerny Cerny.Selector

/-- The same number of stages works for every θ above the cutoff. -/
theorem compression_stages_at {a : ℝ} {n : ℕ}
    (hn : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (a / 2) ∧ n ≤ 2 ^ (2 ^ i))
    (h2 : 2 ≤ (n : ℝ) ^ (a / 2)) (hn0 : 0 < n) :
    ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ a := by
  obtain ⟨i, hi, hb⟩ := hn
  refine ⟨2 ^ i + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [pow_succ]
    omega
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  calc
    _ ≤ (n : ℝ) ^ (a / 2) * (n : ℝ) ^ (a / 2) := by nlinarith only [hi, h2]
    _ = _ := by rw [← Real.rpow_add hn', add_halves]

end Cerny.Effective.Selector
