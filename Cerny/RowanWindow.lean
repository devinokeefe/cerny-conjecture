module

public import Cerny.RowanLimits
public import Cerny.RecordsRegular

/-!
# Rowan (8). Polynomial windows and logarithmic budgets
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Real Filter
open scoped Topology

/-- Two elementary consequences of rounding down the display budget. -/
theorem display_rounding {n L : ℕ} {r : ℝ} (hr : 10 ≤ r)
    (hn : r^4 ≤ n) (hL : (n:ℝ)^2 ≤ r*((L:ℝ)+1)) :
    4*n ≤ L ∧ 1 + (n:ℝ)^2/L ≤ 4*r ∧ (n:ℝ)*r ≤ L := by
  have hr' : 0 < r := by linarith only [hr]
  have hr₁ : 1 ≤ r := by linarith only [hr]
  have hn' : 1 ≤ (n:ℝ) := (one_le_pow₀ hr₁).trans hn
  have h₂ : 2*r^2 ≤ (n:ℝ) := by
    have hh : 2 ≤ r^2 := by nlinarith only [hr]
    exact (show 2*r^2 ≤ r^4 by
      linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg r)]).trans hn
  have hroom : (n:ℝ)*r ≤ L := by
    have h₀ : r ≤ (n:ℝ)*r^2 := by
      have h : r ≤ r^2 := by nlinarith only [hr]
      exact h.trans (le_mul_of_one_le_left (sq_nonneg r) hn')
    apply le_of_mul_le_mul_left _ hr'
    linarith only [hL, h₀, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n)]
  have hL' : 1 ≤ (L:ℝ) := (one_le_mul_of_one_le_of_one_le hn' hr₁).trans hroom
  refine ⟨?_, ?_, hroom⟩
  · have : 4*(n:ℝ) ≤ L := by
      linarith only [hroom, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n)]
    exact_mod_cast this
  · have h : (n:ℝ)^2/L ≤ 2*r := (div_le_iff₀ (zero_lt_one.trans_le hL')).mpr
      (by linarith only [hL, mul_le_mul_of_nonneg_left hL' hr'.le])
    linarith only [h, hr]

theorem eventually_limits {α ξ R : ℝ} (hα : 0 < α) (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4) :
    ∀ᶠ n : ℕ in atTop, Limits n (powerBudget n (2-ξ)) α R ((n:ℝ)^ξ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^ξ) atTop atTop :=
    (tendsto_rpow_atTop hξ).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n / (n:ℝ)^ξ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hξ).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop 10),
    ht.eventually (eventually_ge_atTop (16384*(R+2)/α + 16)),
    ht.eventually (eventually_ge_atTop (2*log 4)),
    hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    ht'.eventually (eventually_gt_atTop (1/α))]
    with n hn₁ hr hc h₄ hlog hnα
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

end Cerny.Rowan
