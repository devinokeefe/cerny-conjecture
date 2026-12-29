module

public import Cerny.RecordsPowers
public import Cerny.RecordsRegular
public import Mathlib.Data.Nat.Log

/-!
# S1. Route time on the common chart

Each positive increment above exponent two suffices for the route
mixer for all sufficiently large automata.
-/

@[expose] public section

open Filter

namespace Cerny.Scale

theorem eventually_route_short {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, 13 * Nat.clog 2 n * n^2 ≤ powerBudget n (2+b) := by
  have hl : Tendsto (fun n : ℕ => (n : ℝ) ^ (b / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hb)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 13),
    RankGrowth.eventually_iteration_index (half_pos hb), eventually_gt_atTop 0]
    with n hn hidx hn'
  obtain ⟨i, hi, ht⟩ := hidx
  have hc : (Nat.clog 2 n : ℝ) ≤ (2 : ℝ) ^ i := by
    exact_mod_cast Nat.clog_le_of_le_pow ht
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hn (hc.trans hi) (by positivity) (by positivity)) (sq_nonneg _)).trans_eq ?_
  rw [← Real.rpow_add hp, add_halves, ← Real.rpow_two, ← Real.rpow_add hp, add_comm b]

end Cerny.Scale
