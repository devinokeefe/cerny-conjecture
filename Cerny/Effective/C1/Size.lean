module

public import Cerny.Effective.Gauge

/-!
# Size conditions from the threshold `big`

Each size condition of the plateau lemmas has the form `L ≤ n^β` or `M log n < n^β`, where `β`
and `1/L` are polynomial in one scale `σ`. These lemmas reduce such conditions to `big K σ ≤ n`
for an absolute `K`.
-/

@[expose] public section

namespace Cerny.Effective.C1

open Real

/-- A polynomial scale `x ≥ (σ/K₁)^{2K₁}` has threshold `big 2 x ≤ big (4 K₁) σ`. -/
theorem big_poly {K₁ : ℕ} (hK : 1 ≤ K₁) {σ x : ℝ} (hσ : 0 < σ)
    (hx : (σ / K₁) ^ (2 * K₁) ≤ x) : big 2 x ≤ big (4 * K₁) σ := by
  unfold big
  apply Real.exp_le_exp.mpr
  have hK1 : (1 : ℝ) ≤ K₁ := by exact_mod_cast hK
  have hy : 0 < (σ / K₁) ^ (2 * K₁) := by positivity
  have h1 : (2 : ℝ) / x ≤ 2 / (σ / K₁) ^ (2 * K₁) :=
    div_le_div_of_nonneg_left (by norm_num) hy hx
  have h2 : ((2 : ℕ) : ℝ) / x = 2 / x := by norm_num
  rw [h2]
  have hx0 : 0 < x := lt_of_lt_of_le hy hx
  have h3 : ((2 : ℝ) / x) ^ 2 ≤ (2 / (σ / K₁) ^ (2 * K₁)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have e1 : ((2 : ℝ) / (σ / K₁) ^ (2 * K₁)) ^ 2 = 4 * ((K₁ : ℝ) / σ) ^ (4 * K₁) := by
    have hy : σ / K₁ = ((K₁ : ℝ) / σ)⁻¹ := by rw [inv_div]
    rw [hy, inv_pow, div_inv_eq_mul, mul_pow, ← pow_mul,
      show 2 * K₁ * 2 = 4 * K₁ by ring]
    norm_num
  have e2 : (((4 * K₁ : ℕ) : ℝ) / σ) ^ (4 * K₁) = (4 : ℝ) ^ (4 * K₁) * ((K₁ : ℝ) / σ) ^ (4 * K₁) := by
    rw [← mul_pow]; push_cast; ring
  rw [e2]
  have h4 : (4 : ℝ) ≤ 4 ^ (4 * K₁) := le_self_pow₀ (by norm_num) (by omega)
  have h5 : 0 ≤ ((K₁ : ℝ) / σ) ^ (4 * K₁) := by positivity
  nlinarith

/-- `clog₂ n ≤ 2 log n + 1`. -/
theorem clog_le_log {n : ℕ} (hn : 2 ≤ n) : (Nat.clog 2 n : ℝ) ≤ 2 * Real.log n + 1 := by
  have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (show 1 < n by omega)
  rw [Nat.pred_eq_sub_one] at h1
  have h2 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have h3 : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < n := by exact_mod_cast h1
  have h4 : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) h3
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢; linarith
  have e : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub h2]; simp
  rw [e] at h4
  have h5 : 0 ≤ (Nat.clog 2 n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Nat.clog 2 n := by exact_mod_cast h2
    linarith
  nlinarith

/-- Above `big 2 x`, `n ≥ 3` when `x ≤ 1`. -/
theorem three_le_of_big {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) {n : ℕ} (hn : big 2 x ≤ n) :
    3 ≤ n := by
  unfold big at hn
  have h1 : (2 : ℝ) ≤ ((2 : ℕ) : ℝ) / x := by
    rw [le_div_iff₀ hx]; push_cast; linarith
  have h2 : (4 : ℝ) ≤ (((2 : ℕ) : ℝ) / x) ^ 2 := by nlinarith
  have h3 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have h4 : Real.exp 4 ≤ Real.exp ((((2 : ℕ) : ℝ) / x) ^ 2) := Real.exp_le_exp.mpr h2
  have : (3 : ℝ) ≤ n := by linarith
  exact_mod_cast this

/-- The window condition `4 clog₂ n ≤ n^γ` above `big 2 (γ/16)`. -/
theorem clog_le_rpow {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {n : ℕ} (hn : big 2 (γ / 16) ≤ n) :
    4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ γ := by
  have h3 := three_le_of_big (by positivity) (by linarith) hn
  have hl := log_lt_rpow_of_big (K := 2) le_rfl hγ hγ1 (M := 16) (by norm_num) hn
  have hc := clog_le_log (show 2 ≤ n by omega)
  have hlog : 1 / 2 ≤ Real.log n := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < n by positivity)
    have : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have : (n : ℝ)⁻¹ ≤ 1 / 3 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  linarith

end Cerny.Effective.C1

namespace Cerny.Effective.C1

/-- A scale bounded below by `σ^m / C` has threshold `big 2 x ≤ big (4 m C) σ`. -/
theorem big_two_le {m C : ℕ} (hm : 1 ≤ m) (hC : 1 ≤ C) {σ x : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hx : σ ^ m / C ≤ x) : big 2 x ≤ big (4 * (m * C)) σ := by
  apply big_poly (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hσ
  refine le_trans ?_ hx
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hmC : 1 ≤ m * C := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hK : (1 : ℝ) ≤ ((m * C : ℕ) : ℝ) := by exact_mod_cast hmC
  rw [div_pow]
  have h1 : σ ^ (2 * (m * C)) ≤ σ ^ m := pow_le_pow_of_le_one hσ.le hσ1 (by nlinarith)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (C : ℝ) ≤ ((m * C : ℕ) : ℝ) ^ (2 * (m * C)) := by
    have : (C : ℝ) ≤ ((m * C : ℕ) : ℝ) := by push_cast; nlinarith
    exact this.trans (le_self_pow₀ hK (by omega))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ σ ^ (2 * (m * C)) := by positivity
  have : 0 ≤ σ ^ m := by positivity
  nlinarith

/-- Thresholds grow with the absolute constant. -/
theorem big_mono_K {K K' : ℕ} (hK : 1 ≤ K) (h : K ≤ K') {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    big K σ ≤ big K' σ := big_le_big hK h hσ le_rfl hσ1

end Cerny.Effective.C1
