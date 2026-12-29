module

public import Cerny.RecordsFamily
public import Cerny.RecordsRouteTime
public import Cerny.PhaseStatSmall

/-!
# S2. Margins for observation and repair

The same repair budget controls the chart word and leaves enough of
the physical horizon to test every command of cost at most H.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny.Stat

universe u

def Window.Margins {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {α δ : ℝ}
    (w : Window A α δ) (P τ η : ℝ) (K₀ ℓ : ℕ) : Prop :=
  let L := (ℓ + 1) * w.b
  let E := (ℓ + 1) * w.d₀
  let p := P / (n : ℝ)^2
  let C := (L : ℝ) + 3 * w.b
  let K := (1 + p * C) / τ
  n ≤ 2^ℓ ∧ 0 < ℓ ∧
    (2 : ℝ)^K₀ * (8 * w.d₀) ≤ (A.rank w.B : ℝ) * τ ∧
    L ≤ 2 * w.H ∧ E ≤ w.d ∧ K + w.d < A.rank w.B ∧
    (L : ℝ) + 2 * K * (n : ℝ)^2 + C ≤ powerBudget n (2 + η) ∧
    (L : ℝ) + 2 * K * (n : ℝ)^2 + C + w.b ≤ w.H

end Cerny.Stat
