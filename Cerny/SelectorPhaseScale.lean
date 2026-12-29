module

public import Cerny.PhaseSizing
public import Cerny.SelectorScale

/-!
# Case B, Parts 3 and 4. Uniform choice of the two scalar parameters

For every θ in the selector interval both power scales satisfy the
same finite inequalities. The logarithm is bounded using the number
of halvings in the compression construction.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Phase.Scales

theorem eventually_selector_sizes {δ θmin : ℝ} (hδ : 0 < δ) (ht : 0 < θmin) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 →
      Sizes n ((n : ℝ) ^ (θ / 200)) ((n : ℝ) ^ (θ / 8)) ∧
      1 ≤ (n : ℝ) ^ (θ / 200) * δ := by
  have he : 0 < θmin / 200 := by positivity
  have hl : Tendsto (fun n : ℕ => (n : ℝ) ^ (θmin / 200)) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [Selector.eventually_compression_stages he, eventually_ge_atTop 1,
    hl.eventually (eventually_ge_atTop 1000000), hl.eventually (eventually_ge_atTop (1 / δ))]
    with n hd hn hx hy
  obtain ⟨D, _, hd, hd'⟩ := hd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  intro θ hθ hθ'
  have hmin := Real.rpow_le_rpow_of_exponent_le hn1
    (show θmin / 200 ≤ θ / 200 by linarith only [hθ])
  refine ⟨⟨hx.trans hmin, ?_, ?_, ?_⟩, (div_le_iff₀ hδ).mp (hy.trans hmin)⟩
  · rw [← Real.rpow_mul_natCast hn0.le]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    push_cast
    linarith
  · rw [← Real.rpow_mul_natCast hn0.le]
    apply le_trans _ (Real.rpow_one (n : ℝ)).le
    apply Real.rpow_le_rpow_of_exponent_le hn1
    push_cast
    linarith only [hθ']
  · have hpow : (n : ℝ) + 1 ≤ 2 ^ D := by exact_mod_cast Nat.succ_le_of_lt hd
    have hlog : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
    apply (Real.log_le_log (by positivity) hpow).trans
    rw [Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog).trans (hd'.trans hmin)

end Cerny.Phase.Scales
