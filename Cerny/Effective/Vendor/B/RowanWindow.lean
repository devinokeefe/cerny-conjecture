module

public import Cerny.RowanWindow

/-!
# Rowan (8). Polynomial windows and logarithmic budgets

Modified copy: `eventually_limits` becomes `limits_at`, with the six size
conditions of its `filter_upwards` as hypotheses. `display_rounding` is used
from the original.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Rowan

open Cerny Cerny.Rowan

open Real

theorem limits_at {α ξ R : ℝ} (hα : 0 < α) (hξ' : ξ ≤ 1/4) {n : ℕ}
    (hn₁ : 1 ≤ n) (hr : 10 ≤ (n:ℝ)^ξ) (hc : 16384*(R+2)/α + 16 ≤ (n:ℝ)^ξ)
    (h₄ : 2*log 4 ≤ (n:ℝ)^ξ) (hlog : log n / (n:ℝ)^ξ < 1/2) (hnα : 1/α < n) :
    Limits n (powerBudget n (2-ξ)) α R ((n:ℝ)^ξ) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast hn₁
  have hn₀ := zero_lt_one.trans_le hn
  have hstate : ((n:ℝ)^ξ)^4 ≤ n := by
    rw [← rpow_mul_natCast hn₀.le]
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hn
      (show ξ * (↑(4:ℕ):ℝ) ≤ 1 by norm_num; linarith only [hξ'])
  have hL : (n:ℝ)^2 ≤ (n:ℝ)^ξ * (powerBudget n (2-ξ) + 1 : ℝ) := calc
    _ = (n:ℝ)^ξ * (n:ℝ)^(2-ξ) := by
      rw [← rpow_add hn₀, show ξ + (2-ξ) = 2 by ring, rpow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)
  obtain ⟨hcov, htr, hroom⟩ := display_rounding hr hstate hL
  refine ⟨hr, hstate, hcov, htr, hroom, ?_, ?_, hc⟩
  · rw [log_mul (by norm_num) hn₀.ne']
    have hh := (div_lt_iff₀ (rpow_pos_of_pos hn₀ ξ)).mp hlog
    linarith only [hh, h₄]
  · rw [mul_comm]
    exact (div_lt_iff₀ hα).mp hnα

end Cerny.Effective.Rowan
