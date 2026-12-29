module

public import Cerny.RowanLimits

/-!
# Rowan (7). Bounding both coefficients of the selector record
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan.Limits

open Real

variable {n C L : ℕ} {p σ r R α : ℝ} (q : Limits n L α R r)
    (z : Prices n C L p σ r)

include q

theorem log_nonneg' : 0 ≤ log (4*(n:ℝ)) := log_nonneg (by linarith only [q.nonempty])

include z

theorem intercept (hα : 0 < α) (hR : 1 ≤ R) :
    let L₀ := 16 * (64 * (R + 2) * (1 + p * ((C : ℝ) + L) + σ) *
        (1 + (n : ℝ)^2 / L) / α + 1) * log (4 * (n : ℝ))
    0 ≤ L₀ ∧ L₀ ≤ r^3 := by
  have hp := z.slope
  have hσ := z.additive
  have hlog := q.log_nonneg'
  have hr := q.pos
  have hR' : 0 < R + 2 := by linarith only [hR]
  have he : 1 + p * ((C : ℝ) + L) + σ ≤ 4 := by
    linarith only [q.bill_step z, q.bill_error z, z.display]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 16 * (64 * (R + 2) * 4 * (4*r) / α + 1) * r := by
      have ht := q.trials
      have hl := q.logarithm
      gcongr
    _ = 16384*(R+2)/α * r^2 + 16*r := by ring
    _ ≤ r^3 := by
      linarith only [mul_le_mul_of_nonneg_right q.constant (sq_nonneg r),
        mul_le_mul_of_nonneg_right q.one hr.le]

theorem slope (hα : 0 < α) (hR : 1 ≤ R) :
    let L₁ := 16 * 64 * (R + 2) * p * C * (1 + (n : ℝ)^2 / L) / α * log (4 * (n : ℝ))
    0 ≤ L₁ ∧ L₁*r^2 ≤ 1 := by
  have hp := z.slope
  have hlog := q.log_nonneg'
  have hr := q.pos
  have hR' : 0 < R + 2 := by linarith only [hR]
  have hK : 4096*(R+2)/α ≤ r := by
    apply le_trans _ (show 16384*(R+2)/α ≤ r by linarith only [q.constant])
    exact div_le_div_of_nonneg_right (by linarith only [hR]) hα.le
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 16 * 64 * (R + 2) * p * C * (4*r) / α * r * r^2 := by
      have ht := q.trials
      have hl := q.logarithm
      gcongr
    _ = (4096*(R+2)/α) * (p*C*r^4) := by ring
    _ ≤ r * (p*C*r^4) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = p * C * r^5 := by ring
    _ ≤ 1 := q.step z (by decide)

end Cerny.Rowan.Limits
