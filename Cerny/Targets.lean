module

public import Cerny.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Statements of the Černý subcubic targets

The final word and reset-threshold theorems are in Cerny.Theorems.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Cerny

universe u

/-- The little-o bound is uniform over the alphabet as well as the automaton.
The alphabet has no size bound other than finiteness. The start state of a mathlib
DFA excludes an empty state set. No connectedness hypothesis is imposed. -/
def UniformSubcubic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
      A.Synchronizing → (A.resetThreshold : ℝ) ≤ ε * (n : ℝ) ^ 3

/-- State sizes tend to infinity, with possibly different finite alphabets at every index. -/
structure Sequence where
  n : ℕ → ℕ
  Letter : ℕ → Type u
  finite : ∀ i, Fintype (Letter i)
  A : (i : ℕ) → DFA (Letter i) (Fin (n i))
  grows : Tendsto n atTop atTop

/-- The two lower bounds obtained in the strict-record argument.
Both constants are fixed along the sequence. -/
def Sequence.RecordBounds (S : Sequence.{u}) : Prop :=
  ∃ ζ β : ℝ, 0 < ζ ∧ 0 < β ∧ ∀ᶠ i in atTop,
    (S.A i).StronglyConnected ∧ (S.A i).Synchronizing ∧
    (S.A i).LargeCongruences β ∧
    ζ * (S.n i : ℝ) ^ 3 ≤ ((S.A i).resetThreshold : ℝ)

/-- Constant limiting density on the open exponent interval.
The assertion does not prescribe either endpoint or an arbitrary subcubic sequence of
lengths. It uses one common limit for all rational powers in the interval. -/
def Sequence.FlatProfile (S : Sequence.{u}) (L : ℝ) : Prop :=
  ∀ p : ℚ, 2 < p → p < 3 →
    Tendsto (fun i => ((S.A i).minRank ⌊(S.n i : ℝ) ^ (p : ℝ)⌋₊ : ℝ) / (S.n i : ℝ))
      atTop (𝓝 L)

/-- The branch having one plateau throughout the open interval is excluded. -/
def CaseBExclusion : Prop :=
  ∀ S : Sequence.{u}, S.RecordBounds → ∀ L : ℝ, S.FlatProfile L → False

/-- Given the two positive density constants, a single exponent and size threshold
apply to every alphabet, price and minimizing word. This excludes simultaneously
subpower price multiplier P and subpower initial cost 1 + P |w| / n².
There is no reset-threshold or rank-profile hypothesis here. -/
def PricedExclusion : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β → ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ,
    ∀ n : ℕ, n₀ ≤ n →
      ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
        A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
        ∀ (P : ℝ) (w : List ι), 1 ≤ P →
          A.PriceMinimizer (P / (n : ℝ) ^ 2) w → α * (n : ℝ) ≤ (A.rank w : ℝ) →
          (n : ℝ) ^ η < P ∨ (n : ℝ) ^ η < 1 + P * w.length / (n : ℝ) ^ 2

end Cerny
