module

public import Cerny.RecordsProduct

/-!
# S2. Rank-product arithmetic for real expected cardinalities
-/

@[expose] public section

namespace Cerny.Stat

/-- S2.3. The numerical implication in the expected-rank product.
The nonpositive combined loss term is retained until the case split. -/
theorem product_numeric {x z r l u e k t c : ℝ}
    (hz : 0 < z) (hr : r ≤ z) (huz : u ≤ z) (hl : l ≤ x)
    (he₀ : 0 ≤ e) (ht₀ : 0 ≤ t)
    (hk : k + u ≤ x) (he : e + r ≤ x)
    (ht : t + r ≤ z + k) (hc : l + r ≤ u + z + c)
    (hprod : z * c ≤ 2 * e * t) :
    l - z ≤ z - r + 2 / z * (x - r) ^ 2 := by
  have he' : e ≤ x - r := by linarith
  have hx := he₀.trans he'
  have ht' : t ≤ x - r + (z - u) := by linarith
  apply le_of_mul_le_mul_left _ hz
  rw [mul_add, ← mul_assoc z (2 / z), mul_div_cancel₀ _ hz.ne']
  by_cases hbig : z ≤ 2 * (x - r)
  · linarith only [mul_le_mul_of_nonneg_left hl hz.le,
      mul_le_mul_of_nonneg_left hr hz.le, mul_le_mul_of_nonneg_right hbig hx]
  · have hp := hprod.trans (mul_le_mul (mul_le_mul_of_nonneg_left he'
      (by norm_num : (0:ℝ) ≤ 2)) ht' ht₀ (by positivity))
    have hq := mul_le_mul_of_nonneg_right (le_of_not_ge hbig) (sub_nonneg.mpr huz)
    linarith only [hp, hq, mul_le_mul_of_nonneg_left hc hz.le]

end Cerny.Stat
