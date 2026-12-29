module

public import Cerny.PhaseSizing

/-!
# B.4. Quantitative margins for the slot tests
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales.Sizes

open Real

variable {n : ℕ} {r R : ℝ} {j : ℕ} (h : Sizes n r R)

include h

lemma mark_le : (marks R : ℝ) ≤ R := Nat.floor_le h.Rpos.le

lemma mark_low : R / 2 ≤ (marks R : ℝ) := by
  unfold marks
  linarith [Nat.lt_floor_add_one R, h.Rbig]

lemma mark_pos : 1 ≤ marks R := Nat.le_floor (by simpa using h.R1)

lemma slot_le : (slots R : ℝ) ≤ R ^ 48 := Nat.floor_le (pow_nonneg h.Rpos.le _)

lemma slot_card : slots R ≤ n := by
  exact Nat.cast_le (α := ℝ) |>.mp
    (h.slot_le.trans ((pow_le_pow_right₀ h.R1 (by decide : 48 ≤ 50000)).trans h.large))

lemma mark_slot : marks R ≤ slots R := by
  apply Nat.floor_mono
  simpa using pow_le_pow_right₀ h.R1 (by decide : 1 ≤ 48)

lemma fit : cuts R * marks R ≤ slots R := by
  apply Nat.le_floor
  rw [Nat.cast_mul]
  apply (mul_le_mul (h.ceil_pow 40) h.mark_le (Nat.cast_nonneg _) (pow_nonneg h.Rpos.le _)).trans
  rw [← pow_succ]
  exact pow_le_pow_right₀ h.R1 (by decide)

lemma rank_many (hn : (n : ℝ) ≤ r * j) : marks R < j := by
  apply Nat.cast_lt (α := ℝ) |>.mp
  apply lt_of_mul_lt_mul_left _ h.rpos.le
  calc
    _ ≤ R * R := mul_le_mul h.r_le_R h.mark_le (Nat.cast_nonneg _) h.Rpos.le
    _ < 2 * R ^ 2 := by linarith [pow_pos h.Rpos 2]
    _ ≤ R ^ 50000 := h.grow (by norm_num) (by decide)
    _ ≤ _ := h.large.trans hn

lemma margin : 100 * r ≤ R := by
  calc
    _ ≤ r * r := mul_le_mul_of_nonneg_right (by linarith [h.minor]) h.rpos.le
    _ = r ^ 2 := (sq _).symm
    _ ≤ _ := (pow_le_pow_right₀ h.r1 (by decide : 2 ≤ 25)).trans h.major

lemma log_bound : Real.log (n + 1 : ℝ) ≤ R ^ 2 := by
  have hR : R ≤ R ^ 2 := by simpa using pow_le_pow_right₀ h.R1 (by decide : 1 ≤ 2)
  exact h.log.trans (h.r_le_R.trans hR)

lemma menu_bound : (5 * (slots R : ℝ) + 9) * Real.log (n + 1 : ℝ) ≤ R ^ 72 := by
  have hlog : 0 ≤ Real.log (n + 1 : ℝ) :=
    log_nonneg (by linarith [h.n1])
  have hv : 5 * (slots R : ℝ) + 9 ≤ 14 * R ^ 48 := by
    linarith [h.slot_le, (one_le_pow₀ h.R1 : 1 ≤ R ^ 48)]
  apply (mul_le_mul hv h.log_bound hlog
    (by have := h.Rpos; positivity)).trans
  rw [mul_assoc, ← pow_add]
  exact h.grow (by norm_num) (by decide)

lemma noise_small : (slots R : ℝ) * (2 * sensitivity R) ≤ 1 / 24 := by
  have hp := h.Rpos
  apply (mul_le_mul_of_nonneg_right h.slot_le (by unfold sensitivity; positivity)).trans
  unfold sensitivity
  have hg := h.grow (x := 48) (by norm_num) (by decide : 48 < 160)
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma discrepancy {E : ℝ} (he : E ≤ r) :
    2 * (2 * E) + (marks R : ℝ) * (slots R * (2 * sensitivity R)) < (marks R : ℝ) / 3 := by
  have hh := mul_le_mul_of_nonneg_left h.noise_small (Nat.cast_nonneg (α := ℝ) (marks R))
  linarith [h.mark_low, h.margin, h.rpos]

end Cerny.Phase.Scales.Sizes
