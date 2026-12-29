module

public import Cerny.LocalInput
public import Mathlib.Tactic.FieldSimp

/-!
# Part 9. The gap above twice the shorter horizon

With x = n^ρ and P = x⁴ the spare charge between s and H/2
is at least x²/6, even when H is as small as n²/x. This absorbs
a rank drop of x and four units for the preparatory words.
-/

@[expose] public section

noncomputable section

namespace Cerny.Local

variable {n x s H : ℝ}

theorem price_margin (hn : 0 < n) (hx : 12 ≤ x) (hH : n ^ 2 / x ≤ H)
    (hs : 0 ≤ s) (hs' : s ≤ n ^ 2 * x) (hgap : (2 + x⁻¹) * s ≤ H) :
    let p := x ^ 4 / n ^ 2
    s ≤ H ∧ x + p * s + 4 ≤ p * H / 2 ∧ 2 + (x + p * s) ≤ x ^ 6 := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  let p := x ^ 4 / n ^ 2
  have hp : 0 < p := by unfold p; positivity
  have hnum : x ^ 3 ≤ p * H := by
    calc
      _ = p * (n ^ 2 / x) := by unfold p; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hH hp.le
  have hs0 : s ≤ H := (le_mul_of_one_le_left hs (by
    linarith only [inv_pos.mpr hx0] : 1 ≤ 2 + x⁻¹)).trans hgap
  have hprod : (2 * x + 1) * s ≤ x * H := by
    have h := mul_le_mul_of_nonneg_left hgap hx0.le
    rwa [← mul_assoc, mul_add, mul_inv_cancel₀ hx0.ne', mul_comm x 2] at h
  have hsq : 6 * (x + 4) ≤ x ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hx hx0.le, hx]
  have hx3 : (4 * x + 2) * (x + 4) ≤ x ^ 3 := by
    calc
      _ ≤ (6 * x) * (x + 4) := mul_le_mul_of_nonneg_right
        (by linarith only [hx]) (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hsq hx0.le]
  have hlen : p * s ≤ x ^ 5 := by
    apply (mul_le_mul_of_nonneg_left hs' hp.le).trans_eq
    unfold p
    field_simp
  refine ⟨hs0, ?_, ?_⟩
  · change x + p * s + 4 ≤ p * H / 2
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * x + 2)).mp
    linarith only [hx3, hnum, mul_le_mul_of_nonneg_left hprod hp.le]
  · change 2 + (x + p * s) ≤ x ^ 6
    have h1 : 1 ≤ x ^ 5 := one_le_pow₀ hx1
    have h2 : x ≤ x ^ 5 := by simpa using pow_le_pow_right₀ hx1 (by decide : 1 ≤ 5)
    have h3 : 4 * x ^ 5 ≤ x ^ 6 := by
      rw [pow_succ' x 5]
      exact mul_le_mul_of_nonneg_right (by linarith only [hx]) (by positivity)
    linarith only [h1, h2, h3, hlen]

end Cerny.Local
