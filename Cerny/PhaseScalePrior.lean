module

public import Cerny.PhaseScaleRecord

/-!
# B.4. Uniform allowance for the terminal estimate
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales.Sizes

variable {n j : ℕ} {r R E : ℝ} (h : Sizes n r R)

include h

/-- B.4.55. The rank lower bound is used to convert the record cost into a
uniform prior bound. -/
theorem prior_le (hE : 0 ≤ E) (hE' : E ≤ r) (hn : (n : ℝ) ≤ r * j) :
    priorBudget n j (priorLevels r) E (tolerance n) (slopeCost n r R) ≤ R ^ 34 := by
  let D := recordBudget n (priorLevels r) E (tolerance n) (slopeCost n r R)
  have hd : 0 < D := recordBudget_pos h.tolerance_pos.le h.cost_nonneg
  have hj : 0 < j := (Nat.zero_le _).trans_lt (h.rank_many hn)
  have hr := h.rpos
  have hR := h.Rpos
  unfold priorBudget
  change 2 * (n * (100 * (21 * D) / j)) ≤ _
  calc
    _ ≤ 2 * (r * j * (100 * (21 * D) / j)) := by gcongr
    _ = 4200 * r * D := by field_simp; ring
    _ ≤ r * r * (r ^ 12 * R ^ 32) := by
      have hb : D ≤ r ^ 12 * R ^ 32 := h.record_le hE hE'
      have hm : 4200 ≤ r := by linarith [h.minor]
      gcongr
    _ = r ^ 14 * R ^ 32 := by ring
    _ ≤ R * R ^ 32 := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ h.r1 (by decide : 14 ≤ 25)).trans h.major) (by positivity)
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ h.R1 (by decide)

end Cerny.Phase.Scales.Sizes
