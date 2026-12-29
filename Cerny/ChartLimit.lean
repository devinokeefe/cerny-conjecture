module

public import Cerny.ChartControl

/-!
# Case B, Part 6.3. Asymptotic choice of the trajectory parameters

An exponent d from the stable image gives exponent d/3 for both the
length margin and the relative rank error of the physical chart.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Chart

theorem eventually_control {δ d : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hd' : d ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      Nonempty (Control n δ ((n : ℝ) ^ d) ((n : ℝ) ^ (d / 3)) ((n : ℝ) ^ (-12 : ℝ))) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / (δ / 100))
  have he : 0 < d / 3 := by positivity
  have hl : Tendsto (fun n : ℕ => (n : ℝ) ^ (d / 3)) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [RankGrowth.eventually_iteration_index he, eventually_gt_atTop 0,
    hl.eventually (eventually_ge_atTop 6), hl.eventually (eventually_gt_atTop (1 / δ)),
    hl.eventually (eventually_ge_atTop (2 * (443 + 2 / δ))),
    hl.eventually (eventually_ge_atTop ((2 : ℝ) ^ K * (1 + 2 / (δ / 100 * δ))))]
    with n hi hn hbig hlarge hratio hrare
  obtain ⟨i, hi, hi'⟩ := hi
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let s := (n : ℝ) ^ (d / 3)
  have hs : 1 ≤ s := (show (1 : ℝ) ≤ 6 by norm_num).trans hbig
  have heq : (n : ℝ) ^ d = s * s * s := by
    unfold s
    rw [← Real.rpow_add hn', ← Real.rpow_add hn']
    congr 1
    ring
  refine ⟨⟨K, 2 ^ i, hn, hδ, hs, (div_lt_iff₀' hδ).mp hlarge, ?_, ?_,
    hi', by positivity, ?_, ((div_lt_iff₀ (by positivity)).mp hK).le, hrare⟩⟩
  · rw [heq]
    exact mul_le_mul_of_nonneg_right (hratio.trans
      (le_mul_of_one_le_left (zero_le_one.trans hs) hs)) (zero_le_one.trans hs)
  · rw [one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hd'])
  · rw [heq]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul hbig hi (by positivity)
      (zero_le_one.trans hs)) (zero_le_one.trans hs)

end Cerny.Chart
