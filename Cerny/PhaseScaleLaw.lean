module

public import Cerny.PhaseScaleLength

/-!
# B.4. Verification of the finite prior hypotheses
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales.Sizes

open Real

variable {n : ℕ} {r R E : ℝ} (h : Sizes n r R)

include h

lemma levels_le : (priorLevels r : ℝ) + 1 ≤ r ^ 2 := by
  have hr := h.rpos
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * r)
  unfold priorLevels
  nlinarith [h.minor]

lemma grid_le : gridSize (priorLevels r) ≤ r ^ 4 := by
  rw [gridSize, show 4 = 2 * 2 by rfl, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h.levels_le _

lemma dyadic : 2 * (n : ℝ) ^ 4 ≤ 2 ^ priorLevels r := by
  have hn := h.npos
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
  have hl : Real.log n ≤ r := (Real.log_le_log hn (by linarith :
    (n : ℝ) ≤ n + 1)).trans h.log
  have h₁ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have h₂ : 1 / 2 ≤ Real.log 2 := by
    have ht := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h₃ : 10 * r ≤ (priorLevels r : ℝ) := Nat.le_ceil _
  push_cast
  linarith [h.r1, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (priorLevels r))]

lemma tolerance_pos : 0 < tolerance n := one_div_pos.mpr (pow_pos h.npos _)
lemma tolerance_le_one : tolerance n ≤ 1 := one_div_le_one_div_of_le
  zero_lt_one (one_le_pow₀ h.n1) |>.trans_eq (div_one _)

lemma retention :
    (n : ℝ) * gridSize (priorLevels r) * (2 * tolerance n) ≤ 1 / 2 := by
  have hn := h.npos
  have hg : 4 * gridSize (priorLevels r) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_left h.grid_le (by norm_num : (0:ℝ) ≤ 4)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.rpos.le h.r_le_R 4)
        (by norm_num : (0:ℝ) ≤ 4)).trans ((h.grow (by norm_num) (by decide)).trans h.large))
  calc
    _ = 2 * gridSize (priorLevels r) / n := by unfold tolerance; field_simp
    _ ≤ _ := by rw [div_le_div_iff₀ hn (by norm_num)]; linarith

lemma terminal_small (hE : 0 ≤ E) (hE' : E ≤ r) : 120 * E ^ 2 ≤ (n + 1 : ℝ) ^ 40 := by
  calc
    _ ≤ 120 * R ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hE (hE'.trans h.r_le_R) _) (by norm_num)
    _ ≤ (n : ℝ) := (h.grow (by norm_num) (by decide)).trans h.large
    _ ≤ n + 1 := by linarith
    _ ≤ _ := by
      simpa using pow_le_pow_right₀ (by linarith [h.n1] : (1:ℝ) ≤ n + 1) (by decide : 1 ≤ 40)

/-- B.4.52. All numerical inputs of the terminal prior at once. -/
theorem law (hE : 0 ≤ E) (hE' : E ≤ r) :
    LawBudget n (priorLevels r) (shift n R) E (tolerance n) (slopeCost n r R) :=
  ⟨h.shift_pos, h.dyadic, h.tolerance_pos, h.tolerance_le_one, h.cost_nonneg,
    h.cost_small, h.prior_shift, h.retention, h.terminal_small hE hE'⟩

end Cerny.Phase.Scales.Sizes
