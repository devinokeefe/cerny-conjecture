module

public import Cerny.PhaseSizing

/-!
# Case B, Part 3.4. Tuple and list cardinalities

A single tuple budget covers all preceding rival lists. The number
of stages pays for the logarithm of the entire tuple space, while
the fan separates all the prescribed terminal collisions at once.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales.Sizes

variable {n : ℕ} {r R : ℝ} (h : Sizes n r R)

include h

theorem tuple_load : marks R * (marks R + lists R * cap R) ≤ pairs R := by
  have hr := h.Rpos
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
  have hm : (marks R : ℝ) ≤ R := Nat.floor_le hr.le
  have hp := mul_le_mul (h.ceil_pow 880) (h.ceil_pow 257)
    (Nat.cast_nonneg _) (pow_nonneg hr.le _)
  rw [← pow_add] at hp
  have hd : R ≤ R ^ (880 + 1 + (257 + 1)) := by
    simpa only [pow_one] using pow_le_pow_right₀ h.R1
      (by decide : 1 ≤ 880 + 1 + (257 + 1))
  apply (mul_le_mul hm (add_le_add (hm.trans hd) hp)
    (by positivity) hr.le).trans
  rw [← two_mul, mul_left_comm R, ← pow_succ']
  exact (h.grow (by norm_num) (b := 1160) (by decide)).trans (Nat.le_ceil _)

theorem tuple_score {m : ℕ} (hm : 0 < m) (hn : (n : ℝ) ≤ r * m) :
    4 * pairs R * (n * secondCap R) < m * (fan R + 1) := by
  have hr := h.Rpos
  have hm' := Nat.cast_pos (α := ℝ) |>.mpr hm
  have hn' := hn.trans (mul_le_mul_of_nonneg_right h.r_le_R hm'.le)
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  apply lt_of_le_of_lt (mul_le_mul
    (mul_le_mul_of_nonneg_left (h.ceil_pow 1160) (by norm_num : (0 : ℝ) ≤ 4))
    (mul_le_mul hn' (h.ceil_pow 1441) (Nat.cast_nonneg _) (by positivity))
    (by positivity) (by positivity))
  calc
    _ = (m : ℝ) * (4 * R ^ ((1160 + 1) + (1441 + 1) + 1)) := by
      rw [pow_succ, pow_add]
      ring
    _ ≤ m * (fan R : ℝ) :=
      mul_le_mul_of_nonneg_left
        ((h.grow (by norm_num) (b := 3200) (by decide)).trans (Nat.le_ceil _)) hm'.le
    _ < _ := mul_lt_mul_of_pos_left (lt_add_one _) hm'

theorem tuple_space : n ^ (2 * pairs R + 1) ≤ 2 ^ stages R := by
  have hn := h.npos
  have hr := h.Rpos
  have hlog : Real.log (n : ℝ) ≤ R := by
    exact ((Real.log_le_log hn (le_add_of_nonneg_right zero_le_one)).trans h.log).trans h.r_le_R
  have hl : 1 / 2 ≤ Real.log 2 := by
    have hz := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2 : ℝ))
    norm_num at hz
    linarith
  have hp : 2 * (pairs R : ℝ) + 1 ≤ 3 * R ^ (1160 + 1) := by
    have hx : (pairs R : ℝ) ≤ R ^ (1160 + 1) := h.ceil_pow _
    have ho : 1 ≤ R ^ (1160 + 1) := one_le_pow₀ h.R1
    linarith only [hx, ho]
  have hs : 6 * R ^ (1160 + 1 + 1) ≤ (stages R : ℝ) :=
    (h.grow (by norm_num) (b := 1200) (by decide)).trans (Nat.le_ceil _)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * (pairs R : ℝ) + 1)).trans
  apply (mul_le_mul_of_nonneg_right hp hr.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  rw [pow_succ] at hs
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 1 / 2))
  exact le_of_eq (by ring)

end Cerny.Phase.Scales.Sizes
