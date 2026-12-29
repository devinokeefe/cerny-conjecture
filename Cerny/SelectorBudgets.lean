module

public import Cerny.SelectorNumbers

/-!
# Case B, Part 3.1. Physical budgets

The first comparison and the repeated loop fit in the compulsory
horizon. The extra prefix of the second comparison fits within the
same horizon when followed by the fixed suffix.
-/

@[expose] public section

noncomputable section

namespace Cerny.Selector

variable {n b B : ℕ} {s θ : ℝ}

theorem first_budget (hs : 8 ≤ s) (hn : s ^ 41 ≤ (n : ℝ))
    (hb : b ≤ B) (hB : (B : ℝ) ≤ (n : ℝ) ^ 2 / s ^ 4) :
    firstSteps n s * n + passages s * (b + B + n) + b ≤ ⌊(n : ℝ) ^ 2 / s⌋₊ := by
  have hp : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hn' : (0 : ℝ) < n := (pow_pos hp 41).trans_le hn
  have hr : (b : ℝ) ≤ (n : ℝ) ^ 2 / s ^ 4 := (Nat.cast_le.mpr hb).trans hB
  have hr' : (n : ℝ) ≤ (n : ℝ) ^ 2 / s ^ 4 := by
    rw [le_div_iff₀ (by positivity), sq]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hs1
      (by decide : (4 : ℕ) ≤ 41)).trans hn) hn'.le
  have hu : (firstSteps n s : ℝ) ≤ (n : ℝ) / (4 * s) := Nat.floor_le (by positivity)
  have hm : (passages s : ℝ) ≤ s ^ 2 := Nat.floor_le (by positivity)
  have hcr : (b : ℝ) + B + n ≤ 3 * ((n : ℝ) ^ 2 / s ^ 4) := by
    linarith only [hr, hr', hB]
  have hlast : (b : ℝ) ≤ (n : ℝ) ^ 2 / s ^ 2 :=
    hr.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hs1 (by decide)))
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ (n : ℝ) / (4 * s) * n + s ^ 2 * (3 * ((n : ℝ) ^ 2 / s ^ 4)) +
        (n : ℝ) ^ 2 / s ^ 2 := add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hu hn'.le)
          (mul_le_mul hm hcr (by positivity) (by positivity))) hlast
    _ = (s / 4 + 4) * ((n : ℝ) ^ 2 / s ^ 2) := by field_simp; ring
    _ ≤ s * ((n : ℝ) ^ 2 / s ^ 2) := mul_le_mul_of_nonneg_right
      (by linarith only [hs]) (by positivity)
    _ = _ := by field_simp

theorem second_budget (n : ℕ) (hs : 8 ≤ s) :
    secondSteps n s * n ≤ ⌊(n : ℝ) ^ 2 / s ^ 40⌋₊ := by
  have hp : 0 < s := by linarith
  apply Nat.le_floor
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.floor_le
    (show (0 : ℝ) ≤ (n : ℝ) / s ^ 40 by positivity)) (Nat.cast_nonneg n)).trans_eq
  ring

theorem budget_eq (hn : (0 : ℝ) < n) (θ : ℝ) (j : ℕ) :
    (n : ℝ) ^ (2 - (j : ℝ) * θ) = (n : ℝ) ^ 2 / ((n : ℝ) ^ θ) ^ j := by
  rw [Real.rpow_sub hn, Real.rpow_two, mul_comm (j : ℝ), Real.rpow_mul hn.le,
    Real.rpow_natCast]

theorem size_power (hn : (1 : ℝ) ≤ n) (hθ : θ ≤ 1 / 100000) :
    ((n : ℝ) ^ θ) ^ 41 ≤ (n : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  exact (Real.rpow_le_rpow_of_exponent_le hn (show θ * (41 : ℕ) ≤ (1 : ℝ) by
    push_cast; linarith)).trans_eq (Real.rpow_one _)

theorem budget_mono (hn : (1 : ℝ) ≤ n) {θ θ' : ℝ} (ht : θ ≤ θ') :
    ⌊(n : ℝ) ^ (2 - θ')⌋₊ ≤ ⌊(n : ℝ) ^ (2 - θ)⌋₊ :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn (sub_le_sub_left ht _))

end Cerny.Selector
