module

public import Cerny.RowanScale

/-!
# Rowan (3) and (7). Concrete scalar budgets

Here r is the factor to be gained at each level. We may use the exact
cap n² and the first ceil(r⁴) draws. No cap-dependent selector is used.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Real

structure Limits (n L : ℕ) (α R r : ℝ) : Prop where
  large : 10 ≤ r
  state : r^4 ≤ n
  coverage : 4*n ≤ L
  trials : 1 + (n : ℝ)^2 / L ≤ 4*r
  room : (n : ℝ)*r ≤ L
  logarithm : log (4*n : ℝ) ≤ r
  alpha : 1 < α*n
  constant : 16384*(R+2)/α + 16 ≤ r

/-- The statistical cost is charged separately for the mixer and
the selector game. -/
structure Prices (n C L : ℕ) (p σ r : ℝ) : Prop where
  slope : 0 ≤ p
  additive : 0 ≤ σ
  small : σ * n ≤ 1
  display : p * L ≤ 1
  step : p * C * r^8 ≤ 1

namespace Limits

variable {n C L : ℕ} {p σ r R α : ℝ} (q : Limits n L α R r)
    (z : Prices n C L p σ r)

include q

theorem one : 1 ≤ r := by linarith only [q.large]

theorem pos : 0 < r := zero_lt_one.trans_le q.one

theorem states : r ≤ n := by
  have h := (pow_le_pow_right₀ q.one (show 1 ≤ 4 by decide)).trans q.state
  rwa [pow_one] at h

theorem nonempty : 1 ≤ (n : ℝ) := q.one.trans q.states

theorem scale : Scale n (n^2) r := by
  refine ⟨q.large, q.nonempty, ?_, ?_⟩
  · exact (log_le_log (by positivity) (show (n:ℝ)+1 ≤ 4*n by
      linarith only [q.nonempty])).trans q.logarithm
  · rw [Nat.cast_pow, sq]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ q.one (show 3 ≤ 4 by decide)).trans q.state) (Nat.cast_nonneg _)

theorem horizon : ⌈r^4⌉₊ ≤ n^2 := by
  rw [Nat.ceil_le, Nat.cast_pow]
  exact q.state.trans (by nlinarith only [q.nonempty])

theorem headroom (hα : 0 < α) (hR : 1 ≤ R) : 10*(R+2) < α*r := by
  have h : 16384*(R+2) ≤ (r-16)*α :=
    (div_le_iff₀ hα).mp (le_sub_iff_add_le.mpr q.constant)
  linarith only [h, hα, hR]

include z

theorem step {i : ℕ} (hi : i ≤ 8) : p * C * r^i ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q.one hi)
    (mul_nonneg z.slope (Nat.cast_nonneg _))).trans z.step

theorem bill_step : p * C ≤ 1 := by simpa using q.step z (i := 0) (by decide)

theorem bill_error : σ ≤ 1 :=
  (le_mul_of_one_le_right z.additive q.nonempty).trans z.small

theorem bill_early :
    (p * ((C:ℝ)*⌈r^4⌉₊ + n + C) + σ) * r ≤ 5 := by
  have hr := q.pos
  have hp := z.slope
  have hc : (⌈r^4⌉₊ : ℝ) ≤ r^4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hi : p*C*r ≤ 1 := by simpa using q.step z (i := 1) (by decide)
  have h₁ : p * C * r * ⌈r^4⌉₊ ≤ 2 :=
    (mul_le_mul_of_nonneg_left hc (show 0 ≤ p * C * r by positivity)).trans
      (by linarith only [q.step z (i := 5) (by decide), hi])
  have h₂ := (mul_le_mul_of_nonneg_left q.room hp).trans z.display
  have h₃ := (mul_le_mul_of_nonneg_left q.states z.additive).trans z.small
  linarith only [h₁, h₂, h₃, hi]

theorem early_gap {l : ℕ} (hα : 0 < α) (hR : 1 ≤ R) (hl : l ≤ C * ⌈r^4⌉₊) :
    ((n:ℝ)+1) * ((R+2) * (p * ((l:ℝ)+n+C) + σ)) < α * n := by
  have hr := q.pos
  have h₁ : 0 < R+2 := by linarith only [hR]
  have hp := z.slope
  have hs := z.additive
  have hl' : (l : ℝ) ≤ (C:ℝ) * ⌈r^4⌉₊ := by exact_mod_cast hl
  have hn := q.nonempty
  apply lt_of_mul_lt_mul_right _ hr.le
  calc
    _ ≤ ((n:ℝ)+1) * ((R+2) * (p * ((C:ℝ)*⌈r^4⌉₊ + n + C) + σ)) * r := by gcongr
    _ ≤ ((n:ℝ)+1) * ((R+2)*5) := by
      rw [mul_assoc ((n:ℝ)+1), mul_assoc (R+2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (q.bill_early z) h₁.le)
        (by positivity)
    _ ≤ 10*(R+2)*n := by
      linarith only [mul_le_mul_of_nonneg_right hn h₁.le]
    _ < α*r*n := mul_lt_mul_of_pos_right (q.headroom hα hR) (zero_lt_one.trans_le hn)
    _ = _ := by ring

end Limits
end Cerny.Rowan
