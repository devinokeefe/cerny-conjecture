module

public import Cerny.ChartLimit

/-!
# Case B, Part 6.3. The control parameters

Modified copy of `Cerny/ChartLimit.lean`: `eventually_control` becomes `control_at`. The count
`K` is fixed as `controlCount δ = ⌊4/(δ/100)⌋ + 1` (his `exists_nat_gt`), and the six inputs of
`filter_upwards` become hypotheses (`0 < d` is no longer needed). The largest is `2^K (1 + 2/(δ²/100)) ≤ n^(d/3)`, which needs
only `log n ≥ O(1/(δ d))`.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Chart

open Cerny Cerny.Chart

/-- The count of `Cerny.Chart.eventually_control`. -/
def controlCount (δ : ℝ) : ℕ := ⌊4 / (δ / 100)⌋₊ + 1

theorem control_at {δ d : ℝ} (hδ : 0 < δ) (hd' : d ≤ 1) {n : ℕ}
    (hi : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (d / 3) ∧ n ≤ 2 ^ (2 ^ i)) (hn : 0 < n)
    (hbig : 6 ≤ (n : ℝ) ^ (d / 3)) (hlarge : 1 / δ < (n : ℝ) ^ (d / 3))
    (hratio : 2 * (443 + 2 / δ) ≤ (n : ℝ) ^ (d / 3))
    (hrare : (2 : ℝ) ^ controlCount δ * (1 + 2 / (δ / 100 * δ)) ≤ (n : ℝ) ^ (d / 3)) :
    Nonempty (Control n δ ((n : ℝ) ^ d) ((n : ℝ) ^ (d / 3)) ((n : ℝ) ^ (-12 : ℝ))) := by
  let K := controlCount δ
  have hK : 4 / (δ / 100) < K := by
    unfold K controlCount; push_cast; exact Nat.lt_floor_add_one _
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

end Cerny.Effective.Chart
