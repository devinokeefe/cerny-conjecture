module

public import Cerny.CaseAOrdered

/-!
# G. Scalar comparisons between pulse size, time and list length
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse

open Filter Real
open scoped Topology

variable {n d m : ℕ} {h s t x y γ : ℝ}

theorem lower_power (hn : 1 < (n:ℝ)) (hd : 0 < (d:ℝ))
    (hl : x < log d / log n) : (n:ℝ)^x ≤ d := by
  apply (log_le_log_iff (by positivity : 0 < (n:ℝ)^x) hd).mp
  rw [log_rpow (zero_lt_one.trans hn)]
  exact ((lt_div_iff₀ (log_pos hn)).mp hl).le

theorem upper_power (hn : 1 < (n:ℝ)) (hd : 0 < (d:ℝ))
    (hu : log d / log n < y) : (d:ℝ) ≤ (n:ℝ)^y := by
  apply (log_le_log_iff hd (by positivity : 0 < (n:ℝ)^y)).mp
  rw [log_rpow (zero_lt_one.trans hn)]
  exact ((div_lt_iff₀ (log_pos hn)).mp hu).le

theorem pulse_room (hn : 1 ≤ (n:ℝ)) (hm : m ≤ n) (ht : 0 ≤ t)
    (hd : (n:ℝ)^x ≤ d) (hc : 2 ≤ (n:ℝ)^(x + t - (1+h))) :
    m * powerBudget n h ≤ d * powerBudget n t := by
  have hp := zero_lt_one.trans_le hn
  have hl : (n:ℝ)^t ≤ 2 * powerBudget n t := by
    have h₁ := one_le_rpow hn ht
    have h₂ : (n:ℝ)^t < (powerBudget n t:ℝ) + 1 := Nat.lt_floor_add_one _
    have h₃ : 1 ≤ powerBudget n t := Nat.le_floor (by simpa using h₁)
    linarith only [h₂, (show (1:ℝ) ≤ powerBudget n t by exact_mod_cast h₃)]
  have hA : 2 * ((m:ℝ) * powerBudget n h) ≤ d * (2 * (powerBudget n t:ℝ)) := calc
    _ ≤ (n:ℝ)^(x+t-(1+h)) * (n * (n:ℝ)^h) := by
      have hi := powerBudget_le (n := n) h
      gcongr
    _ = (n:ℝ)^x * (n:ℝ)^t := by
      rw [show n * (n:ℝ)^h = (n:ℝ)^(1+h) by rw [rpow_add hp, rpow_one],
        ← rpow_add hp, sub_add_cancel, rpow_add hp]
    _ ≤ _ := mul_le_mul hd hl (by positivity) (Nat.cast_nonneg _)
  exact_mod_cast (show (m:ℝ) * powerBudget n h ≤ d * (powerBudget n t:ℝ)
    by linarith only [hA])

theorem pulse_sparse (hn : 1 ≤ (n:ℝ)) (hγ : 0 < γ) (hm : γ*n ≤ m)
    (hd : (d:ℝ) ≤ (n:ℝ)^y) (hc : 800/γ ≤ (n:ℝ)^(1-y)) :
    800*d ≤ m := by
  have hp := zero_lt_one.trans_le hn
  have hi : 800 ≤ γ * (n:ℝ)^(1-y) := by
    rw [mul_comm]
    exact (div_le_iff₀ hγ).mp hc
  have hx : (800:ℝ) * d ≤ m := calc
    _ ≤ γ * (n:ℝ)^(1-y) * (n:ℝ)^y := mul_le_mul hi hd (by positivity) (by positivity)
    _ = γ * n := by rw [mul_assoc, ← rpow_add hp, sub_add_cancel, rpow_one]
    _ ≤ _ := hm
  exact_mod_cast hx

theorem pulse_cells (hn : 1 ≤ (n:ℝ)) (hd : (d:ℝ) ≤ (n:ℝ)^y)
    (hc : 8 ≤ (n:ℝ)^(s-y)) :
    8*d ≤ powerBudget n s := by
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have hp := zero_lt_one.trans_le hn
  exact (mul_le_mul hc hd (by positivity) (by positivity)).trans_eq
    (by rw [← rpow_add hp, sub_add_cancel])

theorem list_room (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, 3200*log n < powerBudget n γ * log 2 := by
  have hi : Tendsto (fun n : ℕ => log n / (n:ℝ)^γ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hlog := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    hi.eventually (gt_mem_nhds (by positivity : (0:ℝ) < log 2 / 6400))] with n hn he
  have h₁ : (n:ℝ)^γ < (powerBudget n γ:ℝ) + 1 := Nat.lt_floor_add_one _
  have h₂ := (div_lt_iff₀ (show 0 < (n:ℝ)^γ by linarith only [hn])).mp he
  have h₃ : (n:ℝ)^γ ≤ 2 * powerBudget n γ := by linarith only [h₁, hn]
  linarith only [h₂, mul_le_mul_of_nonneg_right h₃ hlog.le]

end Cerny.Pulse
