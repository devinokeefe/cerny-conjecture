module

public import Cerny.SelectorPhaseScale

/-!
# Case B, Parts 3 and 4. Uniform choice of the two scalar parameters

Modified copy of `Cerny/SelectorPhaseScale.lean`: `eventually_selector_sizes` becomes
`selector_sizes_at`, with the stage count and the three size conditions as hypotheses.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Phase.Scales

open Cerny Cerny.Phase.Scales

theorem selector_sizes_at {δ θmin : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hd : ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ (θmin / 200)) (hn : 1 ≤ n)
    (hx : 1000000 ≤ (n : ℝ) ^ (θmin / 200)) (hy : 1 / δ ≤ (n : ℝ) ^ (θmin / 200)) :
    ∀ θ : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 →
      Sizes n ((n : ℝ) ^ (θ / 200)) ((n : ℝ) ^ (θ / 8)) ∧
      1 ≤ (n : ℝ) ^ (θ / 200) * δ := by
  obtain ⟨D, _, hd, hd'⟩ := hd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  intro θ hθ hθ'
  have hmin := Real.rpow_le_rpow_of_exponent_le hn1
    (show θmin / 200 ≤ θ / 200 by linarith only [hθ])
  refine ⟨⟨hx.trans hmin, ?_, ?_, ?_⟩, (div_le_iff₀ hδ).mp (hy.trans hmin)⟩
  · rw [← Real.rpow_mul_natCast hn0.le]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    push_cast
    linarith
  · rw [← Real.rpow_mul_natCast hn0.le]
    apply le_trans _ (Real.rpow_one (n : ℝ)).le
    apply Real.rpow_le_rpow_of_exponent_le hn1
    push_cast
    linarith only [hθ']
  · have hpow : (n : ℝ) + 1 ≤ 2 ^ D := by exact_mod_cast Nat.succ_le_of_lt hd
    have hlog : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
    apply (Real.log_le_log (by positivity) hpow).trans
    rw [Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog).trans (hd'.trans hmin)

end Cerny.Effective.Phase.Scales
