module

public import Cerny.ChartTail

/-!
# Case B, Part 6.3. Separation of the chart budgets

Use u = n^a and x = n^d. The lower rank budget is floor(u), the
minimizing word costs at most floor(ux), the chart is tested through
10 floor(ux²), and the comparison horizon is floor(ux³).
-/

@[expose] public section

namespace Cerny.Chart

variable {i n T : ℕ} {u x : ℝ}

theorem chart_times (hu : 1 ≤ u) (hx : 22 ≤ x) (hxn : x ≤ n)
    (ht : T ≤ ⌊u⌋₊) (hn : n ≤ ⌊u⌋₊) (hi : 3 * (2 : ℝ) ^ i ≤ x) :
    let s := ⌊u⌋₊
    let K := ⌊u * x⌋₊
    let L := ⌊u * x ^ 2⌋₊
    let H := ⌊u * x ^ 3⌋₊
    2 ^ i * (s + (T + n)) ≤ K ∧
    K + 10 * L ≤ H ∧
    0 < H ∧
    (K : ℝ) * x ≤ 2 * L ∧
    1 + 10 * n * ((K : ℝ) + 10 * L) / H ≤ 221 * n / x := by
  intro s K L H
  have hu0 : 0 < u := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxt : x ≤ u * x := le_mul_of_one_le_left hx0.le hu
  have hxl : u * x ≤ u * x ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hx0.le hx1) hu0.le
  have hxh : u * x ^ 2 ≤ u * x ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by decide)) hu0.le
  have hhall : u * x ^ 3 ≤ 2 * H := by
    change u * x ^ 3 ≤ 2 * (⌊u * x ^ 3⌋₊ : ℝ)
    linarith only [hx, hxt, hxl, hxh, Nat.lt_floor_add_one (u * x ^ 3)]
  have hL : (L : ℝ) * x ≤ 2 * H := by
    apply le_trans _ hhall
    rw [show u * x ^ 3 = u * x ^ 2 * x by ring]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hx0.le
  have hK : K ≤ L := Nat.floor_mono hxl
  have hH : (0 : ℝ) < H := by
    linarith only [hhall, mul_pos hu0 (pow_pos hx0 3)]
  refine ⟨?_, ?_, Nat.cast_pos.mp hH, ?_, ?_⟩
  · apply Nat.le_floor
    have ht' : s + (T + n) ≤ 3 * s := by
      unfold s
      omega
    have hu' : (s : ℝ) ≤ u := Nat.floor_le hu0.le
    have hm : ((s + (T + n) : ℕ) : ℝ) ≤ 3 * u := by
      apply (Nat.cast_le.mpr ht').trans
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hu' (by norm_num)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2 : ℝ) ^ i)).trans
      (by linarith only [mul_le_mul_of_nonneg_left hi hu0.le])
  · have hle : 11 * (L : ℝ) ≤ H := by
      linarith only [hL, mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg L)]
    have hle' : 11 * L ≤ H := by exact_mod_cast hle
    omega
  · apply (mul_le_mul_of_nonneg_right (Nat.floor_le
      (show 0 ≤ u * x by positivity)) hx0.le).trans
    have hlt := Nat.lt_floor_add_one (u * x ^ 2)
    unfold L
    linarith only [hxt, hxl, hx, hlt]
  have hkl : (K : ℝ) + 10 * L ≤ 11 * L := by
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hK]
  calc
    _ ≤ (n : ℝ) / x + 220 * n / x := by
      apply add_le_add ((one_le_div hx0).mpr hxn)
      rw [div_le_div_iff₀ hH hx0]
      have htight : ((K : ℝ) + 10 * L) * x ≤ 22 * H := by
        linarith only [mul_le_mul_of_nonneg_right hkl hx0.le, hL]
      linarith only [mul_le_mul_of_nonneg_left htight (Nat.cast_nonneg n)]
    _ = _ := by ring

end Cerny.Chart
