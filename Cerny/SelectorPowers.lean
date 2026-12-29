module

public import Cerny.PhaseColumnPrice
public import Cerny.PhaseSizing

/-!
# Case B, Parts 3.4 and 4.1. Products of physical budgets

These estimates use only integer exponents. Multiplying the number of
operations by a shorter time budget pays for all rounding at once.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales

variable {n a b c i j : ℕ} {R : ℝ}

theorem floor_product (h : 1 ≤ R) (hi : (i : ℝ) ≤ R ^ a)
    (hj : j ≤ letters n R b) (hab : a + c ≤ b) :
    i * j ≤ letters n R c := by
  have hp : 0 < R := zero_lt_one.trans_le h
  apply Nat.le_floor
  rw [Nat.cast_mul]
  apply (mul_le_mul hi ((Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity)))
    (Nat.cast_nonneg _) (by positivity)).trans
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm (R ^ a), mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h hab) (sq_nonneg _)

theorem floor_duration (h : 1 ≤ R) (hn : R ^ a ≤ (n : ℝ)) (hb : b ≤ a) :
    n ≤ letters n R b := by
  have hp := zero_lt_one.trans_le h
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity), sq]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h hb).trans hn) (Nat.cast_nonneg _)

theorem floor_normalize (hn : 0 < (n : ℝ)) {θ : ℝ} (hR : R = (n : ℝ) ^ (θ / 8))
    {k : ℝ} (hk : (a : ℝ) / 8 = k) :
    letters n R a = ⌊(n : ℝ) ^ (2 - k * θ)⌋₊ := by
  unfold letters
  rw [hR, ← Real.rpow_mul_natCast hn.le, Real.rpow_sub hn, Real.rpow_two, ← hk]
  rw [show θ / 8 * a = (a : ℝ) / 8 * θ by ring]

theorem ceil_normalize (hn : 1 ≤ (n : ℝ)) {θ : ℝ} (hR : R = (n : ℝ) ^ (θ / 8))
    (ht : 0 ≤ θ) {k : ℝ} (hk : k ≤ (a : ℝ) / 8) :
    (n : ℝ) ^ (k * θ) ≤ (⌈R ^ a⌉₊ : ℝ) := by
  apply le_trans _ (Nat.le_ceil _)
  rw [hR, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  apply Real.rpow_le_rpow_of_exponent_le hn
  linarith only [mul_le_mul_of_nonneg_right hk ht]

theorem horizon_eq (hn : 0 < (n : ℝ)) {θ : ℝ} (hR : R = (n : ℝ) ^ (θ / 8)) :
    horizon n R = Lists.limit n θ :=
  floor_normalize (a := 32) (k := 4) hn hR (by norm_num)

theorem letters_eq (hn : 0 < (n : ℝ)) {θ : ℝ} (hR : R = (n : ℝ) ^ (θ / 8)) :
    letters n R 160 = ⌊(n : ℝ) ^ (2 - 20 * θ)⌋₊ :=
  floor_normalize hn hR (by norm_num)

end Cerny.Phase.Scales
