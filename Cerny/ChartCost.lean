module

public import Cerny.ChartStart

/-!
# Case B, Part 6.4. Uniform price and mixing scales

The full protection budget is affordable and its price together
with the mixing error is absorbed by the physical chart exponent.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Chart

variable {δ θmin : ℝ}

theorem eventually_terminal_cost (hδ : 0 < δ) (hmin : 0 < θmin)
    (ht : θmin ≤ 1 / 100000) :
    ∀ᶠ n : ℕ in atTop, ∀ (P η e r : ℝ), 0 ≤ P → P ≤ (n : ℝ) ^ η → η ≤ θmin →
      e ≤ θmin → r ≤ n →
      let p := P / (n : ℝ) ^ 2
      let H := protectionBudget n θmin
      p * H ≤ 1 ∧ 3 * (p * H) + r * (n : ℝ) ^ (-12 : ℝ) ≤
        δ / 100 * (n : ℝ) ^ (-e) := by
  have hl : Tendsto (fun n : ℕ => (n : ℝ) ^ θmin) atTop atTop :=
    (tendsto_rpow_atTop hmin).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, hl.eventually (eventually_ge_atTop (400 / δ))]
    with n hn hlarge
  intro P η e r hp hP hη he hr
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn'
  have hprice : P / (n : ℝ) ^ 2 * protectionBudget n θmin ≤
      (n : ℝ) ^ (-(2 * θmin)) := by
    have hfloor : (protectionBudget n θmin : ℝ) ≤ (n : ℝ) ^ (2 - 18 * θmin) :=
      Nat.floor_le (by positivity)
    apply (mul_le_mul (div_le_div_of_nonneg_right hP (sq_nonneg _)) hfloor
      (Nat.cast_nonneg _) (by positivity)).trans
    rw [← Real.rpow_two, ← Real.rpow_sub hn0, ← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn'.le (by linarith only [hmin, hη])
  have hmix : r * (n : ℝ) ^ (-12 : ℝ) ≤ (n : ℝ) ^ (-(2 * θmin)) := by
    apply (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (n : ℝ) ^ (-12 : ℝ))).trans
    have h := Real.rpow_le_rpow_of_exponent_le hn'.le
      (by linarith only [ht] : 1 + (-12 : ℝ) ≤ -(2 * θmin))
    simpa only [Real.rpow_add hn0, Real.rpow_one] using h
  refine ⟨(Selector.initial_cost (a := 18 * θmin) hn'
    (by linarith only [hmin, hη]) hp hP).le, ?_⟩
  have hbound : (4 : ℝ) ≤ δ / 100 * (n : ℝ) ^ θmin := by
    linarith only [(div_le_iff₀ hδ).mp hlarge]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn'.le (by linarith only [he] : -θmin ≤ -e))
    (by positivity : 0 ≤ δ / 100))
  have h := mul_le_mul_of_nonneg_right hbound
    (by positivity : 0 ≤ (n : ℝ) ^ (-(2 * θmin)))
  rw [mul_assoc (δ / 100), ← Real.rpow_add hn0, show θmin + -(2 * θmin) = -θmin by ring] at h
  linarith only [hprice, hmix, h]

end Cerny.Chart
