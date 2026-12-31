module

public import Cerny.Main
public import Cerny.Effective.Gauge
public import Cerny.Effective.Interfaces
public import Cerny.Effective.A.Drop

/-!
# The local drop near `n^2` with explicit constants

`Cerny.Local.Drop` (Prop 9.3) is uniform, `∀ α β, ∃ ρ, ∃ n₀`. It is proved by the same
private-state descent as Case B, so its exponent is a descent loss. The explicit version
fixes `ρ = expo K α * expo K β` and the threshold `big K ρ`.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny

universe u

/-- Explicit form of `Cerny.Local.Drop` (statement in `Cerny/Effective/Interfaces.lean`). -/
theorem local_drop_explicit : ∃ K : ℕ, 0 < K ∧ LocalDropExplicit.{u} K := by
  obtain ⟨KF, hKF, hF⟩ := fans_explicit.{u}
  exact ⟨_, Nat.mul_pos (by omega) (by omega), local_drop_at hKF hF⟩

end Cerny.Effective
