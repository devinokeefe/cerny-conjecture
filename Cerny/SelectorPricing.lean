module

public import Cerny.SelectorPowers

/-!
# Case B, Part 3.6. The two compression caps and the cost of bad cells

The second cap also dominates the terminal fibres on the origin set.
The bad origin bound uses the assumed density only through n ≤ r m,
where m denotes the physical rank.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales.Sizes

variable {n : ℕ} {r R θ E : ℝ} (h : Sizes n r R)

include h

theorem first_cap (hR : R = (n : ℝ) ^ (θ / 8)) (ht : 0 ≤ θ) :
    (n : ℝ) ^ ((32 + 1 / 10) * θ) ≤ cap R :=
  ceil_normalize (a := 257) h.n1 hR ht (by norm_num)

theorem second_cap (hR : R = (n : ℝ) ^ (θ / 8)) (ht : 0 ≤ θ) :
    (n : ℝ) ^ ((180 + 1 / 10) * θ) ≤ secondCap R :=
  ceil_normalize (a := 1441) h.n1 hR ht (by norm_num)

theorem origin_cap (he : 1 ≤ E) (he' : E ≤ r) :
    1 + 21 * E ^ 2 ≤ secondCap R := by
  have hE : E ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (zero_le_one.trans he) (he'.trans h.r_le_R) _
  calc
    _ ≤ 22 * R ^ 2 := by linarith only [one_le_pow₀ h.R1 (n := 2), hE]
    _ ≤ R ^ 1441 := h.grow (by norm_num) (by decide)
    _ ≤ _ := Nat.le_ceil _

theorem cost_bad {m : ℕ} (he : 1 ≤ E) (he' : E ≤ r) (hn : (n : ℝ) ≤ r * m) :
    21 * E ^ 2 ≤ (m : ℝ) / 8 := by
  have hE : E ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (zero_le_one.trans he) (he'.trans h.r_le_R) _
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
  apply (mul_le_mul_iff_right₀ h.Rpos).mp
  calc
    _ ≤ R * (21 * R ^ 2 * 8) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num))
          (by norm_num)) h.Rpos.le
    _ = 168 * R ^ 3 := by ring
    _ ≤ R ^ 50000 := h.grow (by norm_num) (by decide)
    _ ≤ _ := h.large.trans (hn.trans (mul_le_mul_of_nonneg_right h.r_le_R (Nat.cast_nonneg _)))

end Cerny.Phase.Scales.Sizes
