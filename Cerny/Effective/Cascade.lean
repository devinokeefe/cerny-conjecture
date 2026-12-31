module

public import Cerny.Effective.Gauge
public import Cerny.Effective.Plateau

/-!
# Threshold arithmetic for the Case A cascade

Every exponent that the Case A cascade passes to a step is bounded below by a power `σ^M` of
one base scale `σ ≤ 1/2`, with `M` an absolute natural number. These lemmas propagate such
bounds through the operations of the cascade (products, division by a constant, the gauge
`(x/K)^K`) and turn them into size thresholds: `σ^M ≤ x` gives `big K x ≤ big (K M) σ`.

`pow_levels_ge` bounds `c^{levels ζ}` below by a descent loss when `c` is polynomial in `ζ`:
`levels ζ ≈ log₂(1/ζ)` and `log(1/c) = O(log(1/ζ))`, and `log²(1/ζ) = O(1/ζ)`.
-/

@[expose] public section

namespace Cerny.Effective

open Real

section Powers

variable {σ : ℝ}

theorem two_pow_ge_nat (K : ℕ) : (K : ℝ) ≤ 2 ^ K := by
  exact_mod_cast (Nat.lt_two_pow_self).le

/-- Dividing by a natural `K` costs `K` in the index of a power of `σ ≤ 1/2`. -/
theorem pow_ge_div (hσ : 0 < σ) (hσ2 : σ ≤ 1 / 2) {m K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx : σ ^ m ≤ x) : σ ^ (m + K) ≤ x / K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : σ ^ K ≤ (1 / 2) ^ K := pow_le_pow_left₀ hσ.le hσ2 K
  have h2 : ((1 : ℝ) / 2) ^ K * K ≤ 1 := by
    rw [one_div_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact two_pow_ge_nat K
  rw [pow_add, le_div_iff₀ hK0]
  have h3 : σ ^ K * K ≤ 1 := (mul_le_mul_of_nonneg_right h1 hK0.le).trans h2
  have h4 : 0 ≤ σ ^ m := by positivity
  calc σ ^ m * σ ^ K * K = σ ^ m * (σ ^ K * K) := by ring
    _ ≤ σ ^ m * 1 := mul_le_mul_of_nonneg_left h3 h4
    _ ≤ x := by rw [mul_one]; exact hx

/-- Products of lower bounds. -/
theorem pow_ge_mul (hσ : 0 < σ) {m m' : ℕ} {x y : ℝ} (hx : σ ^ m ≤ x) (hy : σ ^ m' ≤ y) :
    σ ^ (m + m') ≤ x * y := by
  rw [pow_add]; exact mul_le_mul hx hy (by positivity) ((pow_pos hσ m).le.trans hx)

/-- The gauge `(x/K)^K`. -/
theorem pow_ge_gauge (hσ : 0 < σ) (hσ2 : σ ≤ 1 / 2) {m K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx : σ ^ m ≤ x) : σ ^ ((m + K) * K) ≤ (x / K) ^ K := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (pow_ge_div hσ hσ2 hK hx) K

/-- A threshold at a scale `x ≥ σ^M` is below the threshold `big (K M) σ`. -/
theorem big_le_of_pow_ge {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    {x : ℝ} (hx : σ ^ M ≤ x) : big K x ≤ big (K * M) σ := by
  unfold big
  apply Real.exp_le_exp.mpr
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hσM : 0 < σ ^ M := by positivity
  have hx0 : 0 < x := hσM.trans_le hx
  have hKM' : 1 ≤ K * M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hKM : (1 : ℝ) ≤ ((K * M : ℕ) : ℝ) := by exact_mod_cast hKM'
  -- `K/x ≤ K/σ^M`
  have h1 : (K : ℝ) / x ≤ K / σ ^ M := div_le_div_of_nonneg_left (by positivity) hσM hx
  -- `(K/σ^M)^K ≤ (KM/σ)^(KM)`
  have h2 : (K : ℝ) / σ ^ M ≤ (((K * M : ℕ) : ℝ) / σ) ^ M := by
    rw [div_pow, div_le_div_iff₀ hσM (by positivity)]
    have : (K : ℝ) ≤ ((K * M : ℕ) : ℝ) ^ M := by
      have hk : (K : ℝ) ≤ ((K * M : ℕ) : ℝ) := by
        push_cast; nlinarith [(show (1 : ℝ) ≤ M by exact_mod_cast hM)]
      exact hk.trans (le_self_pow₀ hKM (by omega))
    exact mul_le_mul_of_nonneg_right this hσM.le
  have hb : (1 : ℝ) ≤ ((K * M : ℕ) : ℝ) / σ := by
    rw [le_div_iff₀ hσ]; linarith
  calc ((K : ℝ) / x) ^ K ≤ ((((K * M : ℕ) : ℝ) / σ) ^ M) ^ K :=
        pow_le_pow_left₀ (by positivity) (h1.trans h2) K
    _ = (((K * M : ℕ) : ℝ) / σ) ^ (K * M) := by rw [← pow_mul, mul_comm M K]

/-- The logarithmic size condition `(K₁/x)^K₁ log(2/τ) ≤ log n` for
`τ = exp(-(K₂/y)^K₂)`, from one threshold at a scale `z ≤ min x y`. -/
theorem log_cond {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) {x y z : ℝ} (hz : 0 < z)
    (hz1 : z ≤ 1) (hzx : z ≤ x) (hzy : z ≤ y) {n : ℕ}
    (hn : big (2 * (K₁ + K₂)) z ≤ n) :
    ((K₁ : ℝ) / x) ^ K₁ * Real.log (2 / Real.exp (-((K₂ : ℝ) / y) ^ K₂)) ≤ Real.log n := by
  set K₃ := K₁ + K₂ with hK₃
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hlog : (((2 * K₃ : ℕ) : ℝ) / z) ^ (2 * K₃) ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hn
  have hK3 : (1 : ℝ) ≤ K₃ := by exact_mod_cast (show 1 ≤ K₃ by omega)
  have hb : (1 : ℝ) ≤ (K₃ : ℝ) / z := by rw [le_div_iff₀ hz]; linarith
  have hx0 : 0 < x := hz.trans_le hzx
  have hy0 : 0 < y := hz.trans_le hzy
  have e1 : ((K₁ : ℝ) / x) ^ K₁ ≤ ((K₃ : ℝ) / z) ^ K₃ := by
    have h1 : (K₁ : ℝ) / x ≤ K₃ / z :=
      div_le_div₀ (by positivity) (by rw [hK₃]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K₂])
        hz hzx
    calc ((K₁ : ℝ) / x) ^ K₁ ≤ ((K₃ : ℝ) / z) ^ K₁ := pow_le_pow_left₀ (by positivity) h1 _
      _ ≤ ((K₃ : ℝ) / z) ^ K₃ := pow_le_pow_right₀ hb (by omega)
  have e2 : Real.log (2 / Real.exp (-((K₂ : ℝ) / y) ^ K₂)) ≤ 2 * ((K₃ : ℝ) / z) ^ K₃ := by
    rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h1 : (K₂ : ℝ) / y ≤ K₃ / z :=
      div_le_div₀ (by positivity) (by rw [hK₃]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K₁])
        hz hzy
    have h2 : ((K₂ : ℝ) / y) ^ K₂ ≤ ((K₃ : ℝ) / z) ^ K₃ :=
      (pow_le_pow_left₀ (by positivity) h1 _).trans (pow_le_pow_right₀ hb (by omega))
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have h4 : (1 : ℝ) ≤ ((K₃ : ℝ) / z) ^ K₃ := one_le_pow₀ hb
    linarith
  have e3 : 2 * (((K₃ : ℝ) / z) ^ K₃) ^ 2 ≤ (((2 * K₃ : ℕ) : ℝ) / z) ^ (2 * K₃) := by
    have h1 : (((2 * K₃ : ℕ) : ℝ) / z) ^ (2 * K₃) = 2 ^ (2 * K₃) * (((K₃ : ℝ) / z) ^ K₃) ^ 2 := by
      rw [← pow_mul, mul_comm K₃ 2, ← mul_pow]; push_cast; ring
    rw [h1]
    have h2 : (2 : ℝ) ≤ 2 ^ (2 * K₃) := le_self_pow₀ (by norm_num) (by omega)
    have h3 : 0 ≤ (((K₃ : ℝ) / z) ^ K₃) ^ 2 := by positivity
    nlinarith
  have hp : 0 ≤ ((K₁ : ℝ) / x) ^ K₁ := by positivity
  have hq : 0 ≤ ((K₃ : ℝ) / z) ^ K₃ := by positivity
  calc ((K₁ : ℝ) / x) ^ K₁ * Real.log (2 / Real.exp (-((K₂ : ℝ) / y) ^ K₂))
      ≤ ((K₃ : ℝ) / z) ^ K₃ * (2 * ((K₃ : ℝ) / z) ^ K₃) := mul_le_mul e1 e2
        (by
          rw [Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
          have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
          have : 0 ≤ ((K₂ : ℝ) / y) ^ K₂ := by positivity
          linarith) hq
    _ = 2 * (((K₃ : ℝ) / z) ^ K₃) ^ 2 := by ring
    _ ≤ _ := e3.trans hlog

end Powers

section Levels

/-- `log y ≤ 2 √y`. -/
theorem log_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h := Real.log_le_rpow_div hy (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  linarith [show Real.sqrt y / (1 / 2) = 2 * Real.sqrt y by ring]

/-- `2^{levels ζ} ≤ 2/ζ`. -/
theorem two_pow_levels_le {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) : (2 : ℝ) ^ levels ζ ≤ 2 / ζ := by
  unfold levels
  have hζ' : 1 ≤ 1 / ζ := by rw [le_div_iff₀ hζ]; linarith
  have hm : ⌊1 / ζ⌋₊ ≠ 0 := Nat.one_le_iff_ne_zero.mp ((Nat.one_le_floor_iff _).mpr hζ')
  have h1 : ((2 ^ Nat.log 2 ⌊1 / ζ⌋₊ : ℕ) : ℝ) ≤ ⌊1 / ζ⌋₊ := by
    exact_mod_cast Nat.pow_log_le_self 2 hm
  have h3 : (⌊1 / ζ⌋₊ : ℝ) ≤ 1 / ζ := Nat.floor_le (by positivity)
  rw [pow_succ, show 2 / ζ = 1 / ζ * 2 by ring]
  push_cast at h1
  linarith

/-- A polynomial `c ≥ (ζ/K)^K` raised to `levels ζ` is a descent loss: `c^{levels ζ} ≥
expo (16 K²) ζ`. -/
theorem pow_levels_ge {K : ℕ} (hK : 1 ≤ K) {ζ c : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hc : (ζ / K) ^ K ≤ c) : expo (16 * K ^ 2) ζ ≤ c ^ levels ζ := by
  set L := levels ζ
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  -- `L log 2 ≤ log (2/ζ)`
  have hL : (L : ℝ) * Real.log 2 ≤ Real.log (2 / ζ) := by
    have := Real.log_le_log (by positivity) (two_pow_levels_le hζ hζ1)
    rwa [Real.log_pow] at this
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); norm_num at this ⊢
    linarith
  have hL' : (L : ℝ) ≤ 2 * Real.log (2 / ζ) := by
    have h0 : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- `log c ≥ -K log (K/ζ)`
  have hlc : -((K : ℝ) * Real.log (K / ζ)) ≤ Real.log c := by
    have h1 := Real.log_le_log (by positivity) hc
    rw [Real.log_pow, Real.log_div (by positivity) (by positivity)] at h1
    rw [Real.log_div (by positivity) hζ.ne']
    linarith
  -- the two logarithms are at most `2 √(·)`
  have hz : (1 : ℝ) ≤ 1 / ζ := by rw [le_div_iff₀ hζ]; linarith
  have hs1 : Real.log (2 / ζ) ≤ 2 * Real.sqrt (2 / ζ) := log_le_two_sqrt (by positivity)
  have hs2 : Real.log (K / ζ) ≤ 2 * Real.sqrt (K / ζ) := log_le_two_sqrt (by positivity)
  have hl0 : 0 ≤ Real.log (2 / ζ) := Real.log_nonneg (by rw [le_div_iff₀ hζ]; linarith)
  have hk0 : 0 ≤ Real.log (K / ζ) := Real.log_nonneg (by rw [le_div_iff₀ hζ]; linarith)
  have hsq : Real.sqrt (2 / ζ) * Real.sqrt (K / ζ) ≤ 2 * K / ζ := by
    rw [← Real.sqrt_mul (by positivity)]
    have e : 2 / ζ * (K / ζ) = (2 * K) / ζ ^ 2 := by field_simp
    rw [e, Real.sqrt_le_left (by positivity)]
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 : ℝ) * K ≤ (2 * K) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ζ, mul_le_mul_of_nonneg_right this (sq_nonneg ζ)]
  -- `L · K log(K/ζ) ≤ 16 K² / ζ`
  have hprod : (L : ℝ) * ((K : ℝ) * Real.log (K / ζ)) ≤ ((16 * K ^ 2 : ℕ) : ℝ) / ζ := by
    have h1 : (L : ℝ) * ((K : ℝ) * Real.log (K / ζ)) ≤
        2 * Real.log (2 / ζ) * ((K : ℝ) * Real.log (K / ζ)) :=
      mul_le_mul_of_nonneg_right hL' (by positivity)
    have h2 : Real.log (2 / ζ) * Real.log (K / ζ) ≤ 4 * (Real.sqrt (2 / ζ) * Real.sqrt (K / ζ)) := by
      have := mul_le_mul hs1 hs2 hk0 (by positivity)
      linarith
    have h3 : 2 * Real.log (2 / ζ) * ((K : ℝ) * Real.log (K / ζ)) ≤ 16 * K ^ 2 / ζ := by
      have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hsq (by norm_num)))
        (show (0 : ℝ) ≤ 2 * K by positivity)
      have e : 2 * (K : ℝ) * (4 * (2 * K / ζ)) = 16 * K ^ 2 / ζ := by ring
      nlinarith
    push_cast
    linarith
  -- assemble
  unfold expo
  rw [← Real.exp_log hc0, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hlc (Nat.cast_nonneg (α := ℝ) L)
  nlinarith

end Levels

section Unit

/-- Products of numbers in `[0, 1]`. -/
theorem mul_le_one_of {a b : ℝ} (_ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  calc a * b ≤ 1 * 1 := mul_le_mul ha1 hb1 hb zero_le_one
    _ = 1 := one_mul 1

/-- `t^6 ≤ t^3` on `[0, 1]`. -/
theorem six_le_three {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t * t * t * t * t * t ≤ t * t * t := by
  have h3 : t * t * t ≤ 1 := mul_le_one_of (mul_nonneg h0 h0) (mul_le_one_of h0 h1 h0 h1) h0 h1
  have e : t * t * t * t * t * t = t * t * t * (t * t * t) := by ring
  rw [e]
  exact mul_le_of_le_one_right (by positivity) h3

/-- `t^3 ≤ t` on `[0, 1]`. -/
theorem three_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t * t * t ≤ t := by
  have e : t * t * t = t * (t * t) := by ring
  rw [e]
  exact mul_le_of_le_one_right h0 (mul_le_one_of h0 h1 h0 h1)

end Unit

end Cerny.Effective
