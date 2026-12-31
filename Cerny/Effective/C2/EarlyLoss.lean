module

public import Cerny.Main
public import Cerny.Effective.Gauge
public import Cerny.Effective.CaseAData

/-!
# The early loss at one size

`Cerny.Four.early_loss` at one automaton. Its `∀ᶠ` inputs are the plateau below `n^2` at
`2 - ζ'/2` (`Cerny.Four.early_size`), the route data of the chart below `n^2`, and the size
condition `80 ≤ n^{ζ'/2}`. Here the plateau is `CoarseBelowTwo`, which covers the exponents
`2 - u` with `ξ/3000 ≤ u ≤ 30 ξ`; so `2 - ζ'/2` is covered only when `ξ ≤ 1500 ζ'`.
The finite cores `pre_bounds`, `replay_fits` and `loss_by_replay` are imported unchanged.
-/

@[expose] public section

namespace Cerny.Effective.C2

open Cerny

universe u

/-- `Cerny.Four.early_size` at one size, from `CoarseBelowTwo` at `u = ζ'/2`. -/
theorem early_size_at {ι : Type u} {n : ℕ} {A : DFA ι (Fin n)} {x ξ τ tol ζ' : ℝ}
    (hn : 1 ≤ (n : ℝ)) (f : FirstAt A x ξ τ tol) (hc : CoarseBelowTwo A f.a ξ)
    (hlo : ξ / 3000 ≤ ζ' / 2) (hhi : ζ' / 2 ≤ 30 * ξ) (hu : ζ' / 2 ≤ 20 * ξ) :
    10 * (A.rank f.a - A.minRank (powerBudget n (2 - ζ' / 2)) + 1) ≤ A.rank f.a := by
  have hle : A.minRank (powerBudget n (2 - ζ' / 2)) ≤ A.rank f.a :=
    A.minRank_le (f.short.trans (powerBudget_mono hn (by linarith)))
  have h := (hc (ζ' / 2) hlo hhi).1
  unfold DFA.rankR at h
  have h' : ((10 * (A.rank f.a - A.minRank (powerBudget n (2 - ζ' / 2)) + 1) : ℕ) : ℝ) ≤
      (A.rank f.a : ℝ) := by
    push_cast [Nat.cast_sub hle]
    linarith
  exact_mod_cast h'

end Cerny.Effective.C2
