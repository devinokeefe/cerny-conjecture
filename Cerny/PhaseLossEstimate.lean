module

public import Cerny.PhaseLossPower

/-!
# S1. Physical losses on the original time scales

The factor 80 combines the transfer bound with rounding a power
down to an integral word length.
-/

@[expose] public section

namespace Cerny.Scale.Point.Good

open Real

variable {ι : Type*} {n : ℕ} {q : Point ι} {A : DFA ι (Fin n)}
    {ρ h₁ h₂ : ℝ} (g : q.Good A ρ)

include g

theorem lower (hb : q.H ≤ powerBudget n h₁) :
    (n : ℝ) ^ ρ ≤ (A.activeLoss q.B (powerBudget n h₁) : ℝ) := by
  exact g.gain.trans (A.reference_loss g.select g.short hb)

theorem positive (hb : q.H ≤ powerBudget n h₁) :
    0 < (A.activeLoss q.B (powerBudget n h₁) : ℝ) := by
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 20)
    (g.room.trans (A.reference_loss g.select g.short hb))

theorem log_lower (hn : 1 < (n:ℝ)) (hb : q.H ≤ powerBudget n h₁) :
    ρ ≤ q.logLoss A h₁ := by
  have hp := zero_lt_one.trans hn
  have hh := Real.log_le_log (by positivity) (g.lower hb)
  rw [Real.log_rpow hp] at hh
  exact (le_div_iff₀ (Real.log_pos hn)).mpr hh

/-- S1.12. A finite comparison before taking logarithms. -/
theorem compare_real (hn : 1 ≤ (n:ℝ)) (hb : q.H ≤ powerBudget n h₁) (hh : h₁ ≤ h₂)
    (hh' : 0 ≤ h₂)
    (hs : 64 * (A.rankR (q.s 0) - A.rankR (powerBudget n h₂)) ≤
      A.rankR (powerBudget n h₂) / 2) :
    (A.activeLoss q.B (powerBudget n h₁) : ℝ) * (n : ℝ) ^ h₂ ≤
      80 * (A.activeLoss q.B (powerBudget n h₂) : ℝ) * (n : ℝ) ^ h₁ := by
  have hh₀ : (n : ℝ) ^ h₂ ≤ 2 * (powerBudget n h₂ : ℝ) := by
    have hh₁ : 1 ≤ (n : ℝ) ^ h₂ := Real.one_le_rpow hn hh'
    unfold powerBudget
    have hh₂ : 1 ≤ ⌊(n : ℝ) ^ h₂⌋₊ := Nat.le_floor (by simpa using hh₁)
    have hc : (1:ℝ) ≤ ⌊(n : ℝ) ^ h₂⌋₊ := by exact_mod_cast hh₂
    linarith [Nat.lt_floor_add_one ((n : ℝ) ^ h₂)]
  have hl := A.compare_loss g.select g.short g.room hb (powerBudget_mono hn hh) hs
  have hu := mul_le_mul_of_nonneg_left (powerBudget_le (n := n) h₁)
    (Nat.cast_nonneg (α := ℝ) (A.activeLoss q.B (powerBudget n h₂)))
  exact (mul_le_mul_of_nonneg_left hh₀ (Nat.cast_nonneg _)).trans (by linarith only [hl, hu])

/-- S1.13. The exponent of physical time per unit fractional loss is
nonincreasing up to the explicitly bounded constant term. -/
theorem log_compare (hn : 1 < (n:ℝ)) (hb : q.H ≤ powerBudget n h₁) (hh : h₁ ≤ h₂)
    (hh' : 0 ≤ h₂)
    (hs : 64 * (A.rankR (q.s 0) - A.rankR (powerBudget n h₂)) ≤
      A.rankR (powerBudget n h₂) / 2) :
    h₂ + 1 - q.logLoss A h₂ ≤ h₁ + 1 - q.logLoss A h₁ + Real.log 80 / Real.log n := by
  have hn₀ := zero_lt_one.trans hn
  have hp := g.positive hb
  have hq := g.positive (hb.trans (powerBudget_mono hn.le hh))
  have hmul := g.compare_real hn.le hb hh hh' hs
  have hlog := Real.log_le_log (mul_pos hp (Real.rpow_pos_of_pos hn₀ h₂)) hmul
  rw [Real.log_mul hp.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hq.ne', Real.log_rpow hn₀, Real.log_rpow hn₀] at hlog
  have hl := Real.log_pos hn
  unfold logLoss
  apply le_of_mul_le_mul_right _ hl
  rw [add_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hl.ne',
    div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ hl.ne']
  linarith only [hlog]

end Cerny.Scale.Point.Good
