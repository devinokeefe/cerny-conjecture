module

public import Cerny.ModelBound

/-! # Common linear model. Cost of coordinate sampling -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Real Filter
open scoped Topology

theorem cover_cost (C β : ℝ) (hc : 1 ≤ C) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℕ, 0 < t → ∃ M : ℕ,
      (M:ℝ) ≤ 2*t*(n:ℝ)^β ∧ 16*(n:ℝ)^3*(1-1/(2*C*t))^M < 1 := by
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have hlog := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16:ℝ)),
    hlog.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(16*C)))] with n hn hl
  intro t ht
  have hn1 : 1 ≤ (n:ℝ) := by linarith only [hn]
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := zero_lt_one.trans_le ht1
  let M := ⌈(t:ℝ)*n^β⌉₊
  have hm : (t:ℝ)*n^β ≤ M := Nat.le_ceil _
  refine ⟨M, ?_, ?_⟩
  · have hb := one_le_mul_of_one_le_of_one_le ht1 (one_le_rpow hn1 hβ.le)
    have ha : (M:ℝ) < (t:ℝ)*n^β + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [ha,hb]
  have hx : 1 ≤ 2*C*t :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hc]) ht1
  have hx' : 0 < 2*C*t := zero_lt_one.trans_le hx
  have hpow : (1-1/(2*C*t))^M ≤ exp (-(M:ℝ)/(2*C*t)) := by
    rw [show -(M:ℝ)/(2*C*t) = M * (-(1/(2*C*t))) by ring, exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hx').mpr hx))
      (by linarith only [add_one_le_exp (-(1/(2*C*t)))]) _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (by positivity))
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  apply (log_lt_iff_lt_exp (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
  have hl' : log n / (n:ℝ)^β < 1/(16*C) := hl
  have hb := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hl'
  have hd := Real.log_le_log (by norm_num : (0:ℝ)<16) hn
  apply lt_of_lt_of_le _ ((div_le_div_iff₀ (by positivity) hx').mpr
    (show (n:ℝ)^β * (2*C*t) ≤ (M:ℝ)*(2*C) by
      linarith only [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2*C)]))
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [hb, mul_le_mul_of_nonneg_right hd hc'.le, mul_pos hc' (log_pos (show 1 < (n:ℝ) by linarith only [hn]))]

end Cerny.Model

