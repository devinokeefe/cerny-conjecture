module

public import Cerny.RowanSetting
public import Cerny.RecordsStopLimit

/-!
# Rowan (1)–(8). A common first chart at a fixed polynomial saving
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Stat Filter
open scoped Topology

universe u

/-- The scale ξ must be chosen before the last price. No losses
on longer tests are assumed. -/
structure First (S : Sequence.{u}) (x ξ : ℝ) where
  a : (i : ℕ) → List (S.Letter i)
  G : (i : ℕ) → Draw (S.Letter i)
  B : ℕ → ℕ
  d : ℕ → ℕ
  ρ : ℕ → ℝ
  density : Tendsto (fun i => S.wordDensity i (a i)) atTop (𝓝 x)
  ready : ∀ᶠ i in atTop,
    Route (S.A i) ((S.A i).fullImage (a i)) (G i) (B i) (d i) (ρ i) ∧
    (B i : ℝ) ≤ (S.n i : ℝ)^(2-10*ξ) ∧
    d i * (S.n i : ℝ)^ξ ≤ (S.A i).rank (a i) ∧
    ρ i * (S.n i : ℝ)^4 ≤ 1
  returns : ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop,
    ∀ v : List (S.Letter i), v.length ≤ powerBudget (S.n i) (2-ξ) →
      (↑((S.A i).rank (a i) -
        ((S.A i).act ((S.A i).fullImage (a i)) (v ++ a i)).card) : ℝ) ≤ τ*S.n i

end Cerny.Rowan
