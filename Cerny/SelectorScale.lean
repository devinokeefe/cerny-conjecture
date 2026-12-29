module

public import Cerny.SelectorNumbers
public import Cerny.SelectorCompression
public import Cerny.RecordsPowers

/-!
# Case B, Part 3.3. Arithmetic of the compression length and gain

For a cost n²/y and a loss bound x choose the number D of halvings
at most x, and the count of comparison steps as floor(n/(Dy)).
The bound on the final test is then x⁴y if the input has density δ
and δx is at least eight.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Selector

variable {D n r : ℕ} {x y δ : ℝ}

theorem compression_parameters (hn : (0 : ℝ) < n) (hD : 1 ≤ D)
    (hd : (D : ℝ) ≤ x) (hy : 1 ≤ y) (hcost : 2 * x * y ≤ n)
    (hδ : 0 < δ) (hr : δ * n ≤ (r : ℝ)) (hgain : 8 ≤ δ * x) :
    ∃ J : ℕ, J ≤ n ∧ D * (J * n) ≤ ⌊(n : ℝ) ^ 2 / y⌋₊ ∧
      ∀ H : ℝ, 0 ≤ H → J / (2 * (n : ℝ)) * r * H ≤ 2 * n * x * D → H ≤ x ^ 4 * y := by
  let J := ⌊(n : ℝ) / ((D : ℝ) * y)⌋₊
  have hD' : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hDp : 0 < (D : ℝ) := zero_lt_one.trans_le hD'
  have hxp := hDp.trans_le hd
  have hyp := zero_lt_one.trans_le hy
  have hj : (J : ℝ) ≤ (n : ℝ) / ((D : ℝ) * y) := Nat.floor_le (by positivity)
  refine ⟨J, ?_, ?_, ?_⟩
  · exact Nat.cast_le (α := ℝ) |>.mp
      (hj.trans (div_le_self hn.le (one_le_mul_of_one_le_of_one_le hD' hy)))
  · apply Nat.le_floor
    push_cast
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj hn.le) hDp.le).trans_eq
    field_simp
  have htwo : (2 : ℝ) ≤ n / ((D : ℝ) * y) := by
    rw [le_div_iff₀ (by positivity), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num))
      hyp.le).trans hcost
  have hl : (n : ℝ) / (x * y) / 2 ≤ J := by
    apply le_trans _ (floor_half htwo)
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hn.le (by positivity)
      (mul_le_mul_of_nonneg_right hd hyp.le)) (by norm_num)
  have hq : δ * n / (4 * x * y) ≤ (J : ℝ) / (2 * n) * r := by
    calc
      _ = ((n : ℝ) / (x * y) / 2) / (2 * n) * (δ * n) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  intro H hH hh
  apply le_of_mul_le_mul_left _ (show 0 < δ * n / (4 * x * y) by positivity)
  calc
    _ ≤ (J : ℝ) / (2 * n) * r * H := mul_le_mul_of_nonneg_right hq hH
    _ ≤ _ := hh
    _ ≤ 2 * n * x * x := by gcongr
    _ = 8 / 4 * ((n : ℝ) * x * x) := by ring
    _ ≤ δ * x / 4 * ((n : ℝ) * x * x) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hgain (by norm_num)) (by positivity)
    _ = _ := by field_simp

/-- The same number of stages works for every θ above the cutoff. -/
theorem eventually_compression_stages {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ a := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (a / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos ha)).comp tendsto_natCast_atTop_atTop
  filter_upwards [RankGrowth.eventually_iteration_index (half_pos ha),
    hlim.eventually (eventually_ge_atTop 2), eventually_gt_atTop 0] with n hn h2 hn0
  obtain ⟨i, hi, hb⟩ := hn
  refine ⟨2 ^ i + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [pow_succ]
    omega
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  calc
    _ ≤ (n : ℝ) ^ (a / 2) * (n : ℝ) ^ (a / 2) := by nlinarith only [hi, h2]
    _ = _ := by rw [← Real.rpow_add hn', add_halves]

end Cerny.Selector
