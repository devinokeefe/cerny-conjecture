module

public import Cerny.Effective.Gauge

/-!
# Threshold arithmetic for the explicit Case B steps

Small facts about the gauges `expo` and `big` that the explicit Case B steps use.
-/

@[expose] public section

namespace Cerny.Effective

open Real

theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) h2 k
    _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]

/-- A descent loss is below the density. -/
theorem expo_le_self {K : ℕ} (hK : 1 ≤ K) {α : ℝ} (hα : 0 < α) : expo K α ≤ α := by
  unfold expo
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hl : 1 - α⁻¹ ≤ Real.log α := Real.one_sub_inv_le_log_of_pos hα
  have h1 : -((K : ℝ) / α) ≤ Real.log α := by
    have : (1 : ℝ) / α ≤ K / α := div_le_div_of_nonneg_right hK' hα.le
    rw [one_div] at this; linarith
  calc Real.exp (-((K : ℝ) / α)) ≤ Real.exp (Real.log α) := Real.exp_le_exp.mpr h1
    _ = α := Real.exp_log hα

/-- For a density at most one, a descent loss is below `exp (-K)`. -/
theorem expo_le_exp_neg {K : ℕ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    expo K α ≤ Real.exp (-(K : ℝ)) := by
  unfold expo
  apply Real.exp_le_exp.mpr
  have : (K : ℝ) ≤ K / α := le_div_self (by positivity) hα hα1
  linarith

/-- From a threshold `big K η`, every power `n^s` with `η ≤ s / L` is at least `L`. -/
theorem le_rpow_of_big_le {K : ℕ} (hK : 2 ≤ K) {η s L : ℝ} (hη : 0 < η) (hs : 0 < s)
    (hs1 : s ≤ 1) (hL : 1 ≤ L) (hηs : η ≤ s / L) {n : ℕ} (hn : big K η ≤ n) :
    L ≤ (n : ℝ) ^ s := by
  have hsL : s / L ≤ 1 := (div_le_one (by linarith)).mpr (hs1.trans hL)
  exact le_rpow_of_big le_rfl hs hs1 hL
    ((big_le_big (by norm_num) hK hη hηs hsL).trans hn)

/-- From a threshold `big K η`, `M log n < n^s` whenever `η ≤ s / M`. -/
theorem log_lt_rpow_of_big_le {K : ℕ} (hK : 2 ≤ K) {η s M : ℝ} (hη : 0 < η) (hs : 0 < s)
    (hs1 : s ≤ 1) (hM : 1 ≤ M) (hηs : η ≤ s / M) {n : ℕ} (hn : big K η ≤ n) :
    M * Real.log n < (n : ℝ) ^ s := by
  have hsM : s / M ≤ 1 := (div_le_one (by linarith)).mpr (hs1.trans hM)
  exact log_lt_rpow_of_big le_rfl hs hs1 hM
    ((big_le_big (by norm_num) hK hη hηs hsM).trans hn)

/-- There is a doubling chain (a copy of `exists_double` in `CaseB.lean`, which comes after
the phase bound in that file) `2^i ≤ n^δ`, `n ≤ 2^(2^i)` once `6 log n < n^δ`. -/
theorem exists_double_index {n : ℕ} {δ : ℝ} (hn : 3 ≤ n) (h : 6 * Real.log n < (n : ℝ) ^ δ) :
    ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ δ ∧ n ≤ 2 ^ 2 ^ i := by
  set j := Nat.log 2 n + 1 with hj
  refine ⟨Nat.log 2 j + 1, ?_, ?_⟩
  · have hj0 : j ≠ 0 := by omega
    have h2 : 2 ^ (Nat.log 2 j + 1) ≤ 2 * j := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hj0)
    have hlog : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
      have hp : (2 : ℝ) ^ Nat.log 2 n ≤ n := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have := Real.log_le_log (by positivity) hp
      rw [Real.log_pow] at this
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
        norm_num at this ⊢; linarith
      nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))]
    have hn1 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h8 : Real.exp (1 / 8) < 1 / (1 - 1 / 8) :=
        Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
      have he : Real.exp 1 = Real.exp (1 / 8) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      have : Real.exp 1 < 3 := by
        rw [he]
        calc Real.exp (1 / 8) ^ 8 < (1 / (1 - 1 / 8)) ^ 8 :=
              pow_lt_pow_left₀ h8 (Real.exp_pos _).le (by norm_num)
          _ < 3 := by norm_num
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc (2 : ℝ) ^ (Nat.log 2 j + 1) ≤ 2 * (j : ℝ) := by exact_mod_cast h2
      _ = 2 * ((Nat.log 2 n : ℝ) + 1) := by rw [hj]; push_cast; ring
      _ ≤ 6 * Real.log n := by linarith
      _ ≤ (n : ℝ) ^ δ := h.le
  · have h1 : n < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
    exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2.le)


/-- From a threshold `big K η`, `exp M ≤ n^s` whenever `η M ≤ s`. This is the sharp form for
constants of exponential size such as `2^⌈400/δ⌉`. -/
theorem exp_le_rpow_of_big {K : ℕ} (hK : 1 ≤ K) {η s M : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hs : 0 < s) (hηs : η * M ≤ s) {n : ℕ} (hn : big K η ≤ n) :
    Real.exp M ≤ (n : ℝ) ^ s := by
  unfold big at hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hy : ((K : ℝ) / η) ^ K ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hn
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hb : 1 ≤ (K : ℝ) / η := by rw [le_div_iff₀ hη]; linarith
  have h1 : (K : ℝ) / η ≤ ((K : ℝ) / η) ^ K := by
    calc (K : ℝ) / η = ((K : ℝ) / η) ^ 1 := (pow_one _).symm
      _ ≤ ((K : ℝ) / η) ^ K := pow_le_pow_right₀ hb hK
  have h2 : 1 / η ≤ (K : ℝ) / η := div_le_div_of_nonneg_right hK1 hη.le
  have hlog : 1 / η ≤ Real.log n := h2.trans (h1.trans hy)
  have hM : M ≤ s * Real.log n := by
    have : M ≤ s / η := by rw [le_div_iff₀ hη]; linarith
    calc M ≤ s / η := this
      _ = s * (1 / η) := by ring
      _ ≤ s * Real.log n := mul_le_mul_of_nonneg_left hlog hs.le
  calc Real.exp M ≤ Real.exp (s * Real.log n) := Real.exp_le_exp.mpr hM
    _ = (n : ℝ) ^ s := by rw [Real.rpow_def_of_pos hnpos, mul_comm]

theorem le_exp_self (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

/-- From a threshold `big K η`, `exp M ≤ n^s` whenever `η M ≤ K s` (uses `log n ≥ K/η`). -/
theorem exp_le_rpow_of_big' {K : ℕ} (hK : 1 ≤ K) {η s M : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hs : 0 < s) (hηs : η * M ≤ K * s) {n : ℕ} (hn : big K η ≤ n) :
    Real.exp M ≤ (n : ℝ) ^ s := by
  unfold big at hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hy : ((K : ℝ) / η) ^ K ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hn
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hb : 1 ≤ (K : ℝ) / η := by rw [le_div_iff₀ hη]; linarith
  have h1 : (K : ℝ) / η ≤ ((K : ℝ) / η) ^ K := by
    calc (K : ℝ) / η = ((K : ℝ) / η) ^ 1 := (pow_one _).symm
      _ ≤ ((K : ℝ) / η) ^ K := pow_le_pow_right₀ hb hK
  have hM : M ≤ s * Real.log n := by
    have : M ≤ s * ((K : ℝ) / η) := by
      rw [mul_div_assoc', le_div_iff₀ hη]; linarith
    exact this.trans (mul_le_mul_of_nonneg_left (h1.trans hy) hs.le)
  calc Real.exp M ≤ Real.exp (s * Real.log n) := Real.exp_le_exp.mpr hM
    _ = (n : ℝ) ^ s := by rw [Real.rpow_def_of_pos hnpos, mul_comm]

theorem twelve_le_exp_three : (12 : ℝ) ≤ Real.exp 3 := by
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  have e : Real.exp 3 = Real.exp (3 / 2) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  nlinarith [h]

theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
  norm_num at this ⊢; linarith

/-- From a threshold `big K η` with `K ≥ 2`, `exp M ≤ n^s` whenever `η² M ≤ s`. -/
theorem exp_le_rpow_of_big_sq {K : ℕ} (hK : 2 ≤ K) {η s M : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hs : 0 < s) (hηs : η ^ 2 * M ≤ s) {n : ℕ} (hn : big K η ≤ n) :
    Real.exp M ≤ (n : ℝ) ^ s := by
  unfold big at hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hy : ((K : ℝ) / η) ^ K ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hn
  have hK1 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb1 : 1 / η ≤ (K : ℝ) / η := div_le_div_of_nonneg_right (by linarith) hη.le
  have h1 : (1 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have h2 : (1 / η) ^ 2 ≤ ((K : ℝ) / η) ^ K :=
    (pow_le_pow_left₀ (by positivity) hb1 2).trans (pow_le_pow_right₀ (h1.trans hb1) hK)
  have hM : M ≤ s * Real.log n := by
    have e : (1 / η) ^ 2 = 1 / η ^ 2 := by rw [div_pow, one_pow]
    have : M ≤ s * (1 / η) ^ 2 := by
      rw [e, mul_one_div, le_div_iff₀ (by positivity)]; linarith
    exact this.trans (mul_le_mul_of_nonneg_left (h2.trans hy) hs.le)
  calc Real.exp M ≤ Real.exp (s * Real.log n) := Real.exp_le_exp.mpr hM
    _ = (n : ℝ) ^ s := by rw [Real.rpow_def_of_pos hnpos, mul_comm]

theorem pow_le_self_of_le_one {ξ : ℝ} (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ξ ^ k ≤ ξ := by
  calc ξ ^ k ≤ ξ ^ 1 := pow_le_pow_of_le_one hξ hξ1 hk
    _ = ξ := pow_one ξ

end Cerny.Effective
