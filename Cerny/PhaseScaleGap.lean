module

public import Cerny.PhaseScaleMenu

/-!
# B.4. Exponent checks for concentration and the final counting gain
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales.Sizes

open Real

variable {n : ℕ} {r R θ : ℝ} (h : Sizes n r R)

include h

/-- B.4.50. With K = R^168, log tail budget R^72, and sensitivity R⁻¹⁶⁰,
there are still 62 powers of R between the two sides. -/
theorem gap :
    4 * R ^ 168 * ((cap R : ℝ) / lists R) * (1 + R ^ 72) < sensitivity R ^ 2 := by
  have hp := h.Rpos
  have hd : R ^ 880 ≤ (lists R : ℝ) := Nat.le_ceil _
  have hc : (cap R : ℝ) ≤ R ^ 258 := h.ceil_pow 257
  have ha : 1 + R ^ 72 ≤ 2 * R ^ 72 := by
    linarith [show 1 ≤ R ^ 72 from one_le_pow₀ h.R1]
  calc
    _ ≤ 4 * R ^ 168 * (R ^ 258 / R ^ 880) * (2 * R ^ 72) := by gcongr
    _ = (8 * R ^ 498) / R ^ 880 := by ring
    _ < _ := by
      rw [sensitivity, div_pow, one_pow, ← pow_mul, div_lt_div_iff₀ (by positivity)
        (by positivity), one_mul, mul_assoc, ← pow_add]
      apply lt_of_lt_of_le _ (h.grow (x := 9) (by norm_num) (by decide : 818 < 880))
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

/-- B.4.51. Convert the logarithmic count estimate to the target exponent. -/
theorem final_gain {x : ℝ} (hR : R = (n : ℝ) ^ (θ / 8))
    (hc : R ^ 168 * x ≤ (n : ℝ) * Real.log n) :
    x ≤ (n : ℝ) ^ (2 - 20 * θ - 1 - θ / 2) := by
  have hn := h.npos
  have hp := h.Rpos
  have hlog : Real.log n ≤ R ^ 4 :=
    (Real.log_le_log hn (by linarith : (n : ℝ) ≤ n + 1)).trans
      (h.log_bound.trans (pow_le_pow_right₀ h.R1 (by decide : 2 ≤ 4)))
  calc
    _ ≤ (n : ℝ) / R ^ 164 := by
      apply le_of_mul_le_mul_left _ (pow_pos hp 168)
      apply hc.trans
      apply (mul_le_mul_of_nonneg_left hlog hn.le).trans
      rw [show 168 = 4 + 164 by rfl, pow_add, mul_assoc,
        mul_div_cancel₀ _ (pow_pos hp 164).ne', mul_comm]
    _ = _ := by
      rw [hR, ← Real.rpow_mul_natCast hn.le]
      rw [show 2 - 20 * θ - 1 - θ / 2 = 1 - θ / 8 * (164 : ℕ) by push_cast; ring,
        Real.rpow_sub hn, Real.rpow_one]

end Cerny.Phase.Scales.Sizes
