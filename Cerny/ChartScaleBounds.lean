module

public import Cerny.ChartAverage

/-!
# Case B, Part 6.3. Scalar bounds at the chart scale

Here n is the state count, r and m the two ranks. The ratio x in
the stable interval is much larger than the saving factor s. Only
inequalities between these parameters are used.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {n r m x s δ ε τ : ℝ}

theorem error_bound (hδ : 0 < δ) (hn : 0 < n) (hr : δ * n ≤ r)
    (hm : 0 < m) (hm' : m ≤ n) (hs : 0 < s) (hx : 0 < x)
    (hg : 2 * (443 + 2 / δ) * s ≤ x) (he : ε ≤ 1 / x) :
    m * (ε + 2 * (221 * n / x) / m + 2 * (n / x) / r) ≤ n / (2 * s) := by
  have hr' := lt_of_lt_of_le (mul_pos hδ hn) hr
  have hleft : m * ε ≤ n / x := by
    exact (mul_le_mul_of_nonneg_left he hm.le).trans
      (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 1 / x))
  have hright : m * (2 * (n / x) / r) ≤ (2 / δ) * (n / x) := by
    have hmn : m * δ ≤ r := by nlinarith only [mul_le_mul_of_nonneg_left hm' hδ.le, hr]
    field_simp
    exact hmn
  have ht : (443 + 2 / δ) * (n / x) ≤ n / (2 * s) := by
    rw [← mul_div_assoc, mul_comm _ n]
    apply (div_le_div_iff₀ hx (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left hg hn.le]
  rw [mul_add, mul_add, mul_div_cancel₀ _ hm.ne']
  exact (add_le_add (add_le_add hleft le_rfl) hright).trans
    (le_trans (le_of_eq (by ring)) ht)

theorem stable_error_bound (hδ : 0 < δ) (hn : 0 < n) (hs : 0 < s) (hx : 0 < x)
    (hg : 2 * (443 + 2 / δ) * s ≤ x) :
    221 * n / x ≤ n / (2 * s) := by
  apply (div_le_div_iff₀ hx (by positivity)).mpr
  have h : 2 * 221 * s ≤ x := by
    have : (221 : ℝ) ≤ 443 + 2 / δ := by
      linarith only [show 0 ≤ (2 : ℝ) / δ by positivity]
    exact (mul_le_mul_of_nonneg_right (by linarith) hs.le).trans hg
  linarith only [mul_le_mul_of_nonneg_left h hn.le]

theorem multiplicity_bounds {k : ℕ} (hδ' : δ ≤ 1)
    (hn : 0 < n) (hr : δ * n ≤ r) (hm : r ≤ m) (hm' : m ≤ n)
    (hs : 0 < s) (hs' : 1 < δ * s)
    (hk : |(k : ℝ) * r - m| ≤ n / (2 * s)) :
    1 ≤ k ∧ (k : ℝ) * δ ≤ 2 := by
  have hsmall : n / (2 * s) < δ * n := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [mul_lt_mul_of_pos_right hs' hn, hn]
  have h1 := abs_le.mp hk
  constructor
  · by_contra! h
    have he : k = 0 := by omega
    rw [he, Nat.cast_zero, zero_mul] at h1
    linarith only [h1.1, hsmall, hr, hm]
  · apply (mul_le_mul_iff_left₀ hn).mp
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
      mul_le_mul_of_nonneg_right hδ' hn.le, h1.2, hsmall, hm']

theorem multiplicity_gap {k : ℕ} (hδ' : δ ≤ 1)
    (hk : (k : ℝ) * δ ≤ 2) :
    (k : ℝ) * (1 + 2 * (δ / 100)) ≤ (1 - δ / 100) * (k + 1) := by
  linarith only [hk, hδ']

theorem bad_scale {K : ℕ} (hδ : 0 < δ) (hn : 0 < n) (hr : δ * n ≤ r)
    (hτ : 0 < τ) (hs : 0 < s) (he : ε ≤ 1 / s)
    (hK : (2 : ℝ) ^ K * (1 + 2 / (τ * δ)) ≤ s) :
    (2 : ℝ) ^ K * (ε + n / s / (τ / 2 * r)) ≤ 1 := by
  have hr' := lt_of_lt_of_le (mul_pos hδ hn) hr
  have h : n / s / (τ / 2 * r) ≤ 2 / (τ * δ) / s := by
    field_simp
    linarith only [hr]
  apply (mul_le_mul_of_nonneg_left (add_le_add he h) (by positivity : 0 ≤ (2 : ℝ) ^ K)).trans
  rw [← add_div, ← mul_div_assoc, div_le_iff₀ hs, one_mul]
  exact hK

end Cerny.Chart
