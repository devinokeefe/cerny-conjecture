module

public import Cerny.RecordsRouteTime

/-!
# S1. Route time on the common chart

Each positive increment above exponent two suffices for the route
mixer for all sufficiently large automata.

Modified copy: `eventually_route_short` becomes `route_short_at`, with its three
size conditions as hypotheses (the second is the conclusion of
`RankGrowth.eventually_iteration_index` at `b/2`).
-/

@[expose] public section

namespace Cerny.Effective.Scale

open Cerny Cerny.Scale

theorem route_short_at {b : ℝ} {n : ℕ} (hn : 13 ≤ (n : ℝ) ^ (b / 2))
    (hidx : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (b / 2) ∧ n ≤ 2 ^ (2 ^ i)) (hn' : 0 < n) :
    13 * Nat.clog 2 n * n^2 ≤ powerBudget n (2+b) := by
  obtain ⟨i, hi, ht⟩ := hidx
  have hc : (Nat.clog 2 n : ℝ) ≤ (2 : ℝ) ^ i := by
    exact_mod_cast Nat.clog_le_of_le_pow ht
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hn (hc.trans hi) (by positivity) (by positivity)) (sq_nonneg _)).trans_eq ?_
  rw [← Real.rpow_add hp, add_halves, ← Real.rpow_two, ← Real.rpow_add hp, add_comm b]

end Cerny.Effective.Scale
