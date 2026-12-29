module

public import Cerny.PhaseUniformCost

/-!
# S1. Physical charged time H n / d
-/

@[expose] public section

namespace Cerny.Scale.Point.Charged

variable {ι : Type*} {n : ℕ} {q : Point ι} {A : DFA ι (Fin n)}
    {ρ p ε h : ℝ} {K : ℕ} (b : q.Charged A ρ p ε h K)

include b

lemma loss_pos : 0 < (A.activeLoss q.B (K * powerBudget n h) : ℝ) :=
  (b.toGood.positive b.fits).trans_le b.monotone_loss

lemma size_pos : 0 < (n:ℝ) := by
  have hpos := b.loss_pos
  have hmax := (A.activeLoss_le q.B (K * powerBudget n h)).trans (A.rank_le_card _)
  rw [Fintype.card_fin] at hmax
  exact hpos.trans_le (Nat.cast_le.mpr hmax)

/-- S1.22. The charged time is at most n^(3−ρ+ε) throughout the band. -/
theorem cost_upper :
    (powerBudget n h : ℝ) * n / A.activeLoss q.B (K * powerBudget n h) ≤
      (n:ℝ) ^ (3 - ρ + ε) := by
  have hn := b.size_pos
  apply (div_le_iff₀ b.loss_pos).mpr
  apply (mul_le_mul_of_nonneg_right (powerBudget_le h) hn.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left b.floor_loss (by positivity))
  rw [← Real.rpow_add hn, show 3 - ρ + ε + (h - 2 + ρ - ε) = h + 1 by ring,
    Real.rpow_add hn, Real.rpow_one]

/-- S1.23. The matching lower time exponent allows a factor of two
for rounding down the physical budget. -/
theorem cost_lower :
    (n:ℝ) ^ (p - ε) ≤
      2 * ((powerBudget n h : ℝ) * n / A.activeLoss q.B (K * powerBudget n h)) := by
  have hn := b.size_pos
  have hnat : 0 < n := Nat.cast_pos.mp hn
  have hbudget : 1 ≤ (powerBudget n h : ℝ) := by
    have hx := b.toGood.quadratic.trans (b.short.trans b.fits)
    exact_mod_cast ((pow_pos hnat 2).trans_le hx : 1 ≤ powerBudget n h)
  have hfloor : (n:ℝ) ^ h ≤ 2 * (powerBudget n h : ℝ) := by
    unfold powerBudget at hbudget ⊢
    linarith only [hbudget, Nat.lt_floor_add_one ((n:ℝ) ^ h)]
  rw [← mul_div_assoc, le_div_iff₀ b.loss_pos]
  apply (mul_le_mul_of_nonneg_left b.cap (by positivity)).trans
  rw [← Real.rpow_add hn, show p - ε + (1 + h - p + ε) = h + 1 by ring,
    Real.rpow_add hn, Real.rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hfloor hn.le

end Cerny.Scale.Point.Charged
