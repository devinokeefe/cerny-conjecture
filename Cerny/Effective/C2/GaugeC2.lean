module

public import Cerny.Effective.Gauge

/-!
# Threshold arithmetic for the chart and return bounds

Above `big K s`, every size condition of the form `L ≤ n^β` or `M log n ≤ n^β` holds when
`β ≥ s/a` and `L, M ≤ (a/s)^c`, for an absolute `K` depending only on `a` and `c`.
-/

@[expose] public section

namespace Cerny.Effective.C2

open Cerny.Effective Real

theorem log_big {K : ℕ} {s : ℝ} {n : ℕ} (hn : big K s ≤ n) :
    ((K : ℝ) / s) ^ K ≤ Real.log n := by
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  rw [Real.le_log_iff_exp_le hnpos]; exact hn

/-- `L ≤ n^β` above `big K s`, for `L ≤ (a/s)^c` and `β ≥ s/a`, once `c a^2 ≤ K^2`. -/
theorem pow_ge_of_big {K a c : ℕ} {s β L : ℝ} {n : ℕ} (hK : 2 ≤ K) (ha : 1 ≤ a)
    (hKa : (c : ℝ) * a ^ 2 ≤ (K : ℝ) ^ 2) (hs : 0 < s) (hs1 : s ≤ 1)
    (hβ : s / a ≤ β) (hL1 : 1 ≤ L) (hL : L ≤ ((a : ℝ) / s) ^ c) (hn : big K s ≤ n) :
    L ≤ (n : ℝ) ^ β := by
  have hy := log_big hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have ha0 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKs : 1 ≤ (K : ℝ) / s := by rw [le_div_iff₀ hs]; linarith
  have hsq : ((K : ℝ) / s) ^ 2 ≤ ((K : ℝ) / s) ^ K := pow_le_pow_right₀ hKs hK
  have has : 0 < (a : ℝ) / s := by positivity
  -- log L ≤ c log(a/s) ≤ c a / s
  have hlogL : Real.log L ≤ c * ((a : ℝ) / s) := by
    calc Real.log L ≤ Real.log (((a : ℝ) / s) ^ c) := Real.log_le_log (by linarith) hL
      _ = c * Real.log ((a : ℝ) / s) := by rw [Real.log_pow]
      _ ≤ c * ((a : ℝ) / s) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          linarith [Real.log_le_sub_one_of_pos has]
  -- β log n ≥ (s/a) (K/s)^2 = K^2 / (a s) ≥ c a / s
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have hmain : c * ((a : ℝ) / s) ≤ β * Real.log n := by
    have h1 : s / a * ((K : ℝ) / s) ^ 2 ≤ β * Real.log n :=
      mul_le_mul hβ (hsq.trans hy) (by positivity) hβ0
    have h2 : c * ((a : ℝ) / s) ≤ s / a * ((K : ℝ) / s) ^ 2 := by
      rw [show s / a * ((K : ℝ) / s) ^ 2 = (K : ℝ) ^ 2 / (a * s) by field_simp]
      rw [show (c : ℝ) * (a / s) = c * a ^ 2 / (a * s) by field_simp]
      exact div_le_div_of_nonneg_right hKa (by positivity)
    linarith
  calc L = Real.exp (Real.log L) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (β * Real.log n) := Real.exp_le_exp.mpr (hlogL.trans hmain)
    _ = (n : ℝ) ^ β := by rw [Real.rpow_def_of_pos hnpos, mul_comm]

/-- `M log n ≤ n^β` above `big K s`, for `M ≤ (a/s)^c` and `β ≥ s/a`, once `c + 2 ≤ K` and
`2a ≤ K`. -/
theorem log_le_of_big {K a c : ℕ} {s β M : ℝ} {n : ℕ} (hK : c + 2 ≤ K) (ha : 1 ≤ a)
    (hKa : 2 * a ≤ K) (hs : 0 < s) (hs1 : s ≤ 1) (hβ : s / a ≤ β) (hM0 : 0 ≤ M)
    (hM : M ≤ ((a : ℝ) / s) ^ c) (hn : big K s ≤ n) :
    M * Real.log n ≤ (n : ℝ) ^ β := by
  have hy := log_big hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have ha0 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set y := Real.log n
  have has1 : 1 ≤ (a : ℝ) / s := by rw [le_div_iff₀ hs]; linarith
  have h2a : 2 * ((a : ℝ) / s) ≤ (K : ℝ) / s := by
    rw [mul_div_assoc']; apply div_le_div_of_nonneg_right _ hs.le; exact_mod_cast hKa
  -- y ≥ (K/s)^K ≥ (2a/s)^(c+2) ≥ 4 (a/s)^(c+2)
  have hy2 : 4 * ((a : ℝ) / s) ^ (c + 2) ≤ y := by
    have h1 : (2 * ((a : ℝ) / s)) ^ (c + 2) ≤ ((K : ℝ) / s) ^ (c + 2) :=
      pow_le_pow_left₀ (by positivity) h2a _
    have h2 : ((K : ℝ) / s) ^ (c + 2) ≤ ((K : ℝ) / s) ^ K :=
      pow_le_pow_right₀ (by linarith) hK
    have h3 : 4 * ((a : ℝ) / s) ^ (c + 2) ≤ (2 * ((a : ℝ) / s)) ^ (c + 2) := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (c + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hy0 : 0 ≤ y := le_trans (by positivity) hy2
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  -- (β y)^2 / 2 ≥ M y
  have hkey : M * y ≤ (β * y) ^ 2 / 2 := by
    have hb2 : (s / a) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by positivity) hβ 2
    have hsa : (s / a) ^ 2 * ((a : ℝ) / s) ^ 2 = 1 := by field_simp
    -- M ≤ (a/s)^c ≤ (a/s)^(c+2) / ... use y ≥ 4 (a/s)^(c+2)
    have hMy : 2 * M ≤ β ^ 2 * y := by
      have h1 : 2 * M ≤ 2 * ((a : ℝ) / s) ^ c := by linarith
      have h2 : 2 * ((a : ℝ) / s) ^ c ≤ (s / a) ^ 2 * y := by
        have : 4 * ((a : ℝ) / s) ^ (c + 2) * (s / a) ^ 2 = 4 * ((a : ℝ) / s) ^ c := by
          rw [pow_add]; field_simp
        nlinarith
      nlinarith
    nlinarith
  have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ β * y)
  calc M * y ≤ (β * y) ^ 2 / 2 := hkey
    _ ≤ 1 + β * y + (β * y) ^ 2 / 2 := by nlinarith
    _ ≤ Real.exp (β * y) := hq
    _ = (n : ℝ) ^ β := by rw [Real.rpow_def_of_pos hnpos, mul_comm]

/-- `L ≤ n^β` above `big K s`, for `log L ≤ C/s^2` and `β ≥ s`, once `3 ≤ K` and `C ≤ K^3`. -/
theorem pow_ge_of_big_exp {K : ℕ} {s β L C : ℝ} {n : ℕ} (hK : 3 ≤ K) (hKC : C ≤ (K : ℝ) ^ 3)
    (hs : 0 < s) (hs1 : s ≤ 1) (hβ : s ≤ β) (hL1 : 1 ≤ L) (hL : Real.log L ≤ C / s ^ 2)
    (hn : big K s ≤ n) : L ≤ (n : ℝ) ^ β := by
  have hy := log_big hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hK3 : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hKs : 1 ≤ (K : ℝ) / s := by rw [le_div_iff₀ hs]; linarith
  have h3 : ((K : ℝ) / s) ^ 3 ≤ ((K : ℝ) / s) ^ K := pow_le_pow_right₀ hKs hK
  have hβ0 : 0 ≤ β := le_trans hs.le hβ
  have hmain : C / s ^ 2 ≤ β * Real.log n := by
    have h1 : s * ((K : ℝ) / s) ^ 3 ≤ β * Real.log n :=
      mul_le_mul hβ (h3.trans hy) (by positivity) hβ0
    have h2 : C / s ^ 2 ≤ s * ((K : ℝ) / s) ^ 3 := by
      rw [show s * ((K : ℝ) / s) ^ 3 = (K : ℝ) ^ 3 / s ^ 2 by field_simp]
      exact div_le_div_of_nonneg_right hKC (by positivity)
    linarith
  calc L = Real.exp (Real.log L) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp (β * Real.log n) := Real.exp_le_exp.mpr (hL.trans hmain)
    _ = (n : ℝ) ^ β := by rw [Real.rpow_def_of_pos hnpos, mul_comm]

end Cerny.Effective.C2
