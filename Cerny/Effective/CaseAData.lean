module

public import Cerny.Main
public import Cerny.Effective.Gauge
public import Cerny.Effective.Plateau
public import Cerny.Effective.Vendor.C2.ChartOne

/-!
# Case A at one size: the data structures

O'Keefe's Case A is stated on sequences (`Cerny.CaseASequence`, `Cerny.CaseASequence.PreTwo`)
with limits of rank densities. Here each sequence structure is replaced by a structure at one
size `n`, with an explicit tolerance in place of each limit:

* `Windows`: single-size `Cerny.Sequence.ProfileDrop` (first and last window, integer ratio,
  terminal price);
* `ChartAt`: single-size `Cerny.Scale.Routed` (Prop 10.1), as
  `Cerny.Effective.Scale.ChartOne`, with the chart density;
* `SmallAt`: single-size `Cerny.CaseASequence.SmallReturns` (§11–12);
* `FirstAt`: single-size `Cerny.Rowan.First` with the `PreTwo` interval below `n^2`;
* `SelectorAt`: single-size `Cerny.Rowan.Selector`.

The statements that produce them are in `Cerny/Effective/CaseA.lean`. This file holds only the
structures, so that the helper files can import them.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny

universe u

variable {ι : Type u} {n : ℕ}

/-- Single-size `Cerny.Sequence.ProfileDrop`: a first window near exponent `2` and a last
window near `3`, each flat within `tol`, densities `x ≈ k z` with `k ≥ 2`, and a terminal
price minimizer. The start offsets are at most `c` times the widths. Flatness within `tol`
replaces a fine sandwich with tolerance `n^{-κ}/6`: the window lemmas reach `tol` by `fine` once `n^κ ≥ 2/tol`. -/
structure Windows (A : DFA ι (Fin n)) (c tol : ℝ) where
  p₀ : ℝ
  p₁ : ℝ
  q₀ : ℝ
  q₁ : ℝ
  x : ℝ
  z : ℝ
  k : ℕ
  two_lt : 2 < p₀
  first_lt : p₀ < p₁
  middle : p₁ < q₀
  last_lt : q₀ < q₁
  lt_three : q₁ < 3
  start : p₀ - 2 ≤ c * (p₁ - p₀)
  finish : 3 - q₁ ≤ c * (q₁ - q₀)
  flat_first : ∀ h, p₀ ≤ h → h ≤ p₁ → |prof A h - x| ≤ tol
  flat_last : ∀ h, q₀ ≤ h → h ≤ q₁ → |prof A h - z| ≤ tol
  two_le : 2 ≤ k
  multiple : |x - k * z| ≤ tol
  P : ℝ
  one_le : 1 ≤ P
  w : List ι
  price : A.PriceMinimizer (P / (n : ℝ) ^ 2) w
  terminal_le : (A.rank w : ℝ) / n ≤ z + tol

/-- The smaller of the two window widths. -/
noncomputable def Windows.width {A : DFA ι (Fin n)} {c tol : ℝ} (W : Windows A c tol) : ℝ :=
  min (W.p₁ - W.p₀) (W.q₁ - W.q₀)

/-- The first chart at one size: `ChartOne` (the content
of `Cerny.Scale.Common` and `Cerny.Scale.Routed` at one automaton: a good chart point, the
route length, a horizon below `n^{2+ε₀/4}` and the coarse inequality at `p - ε₀/4`), with
density at least `α` and chart density within `tol` of the first window's level. The chart
density is needed for the integer ratio `|QB|/|Qw| ≈ k` at tolerance `1/10`, with `k` up to
`1/(2ζ)`. -/
structure ChartAt (A : DFA ι (Fin n)) {c tol : ℝ} (W : Windows A c tol) (α ρ p ε₀ : ℝ) where
  q : Scale.Point ι
  one : Cerny.Effective.Scale.ChartOne A q ρ p ε₀
  dense : α * (n : ℝ) ≤ A.rank q.B
  density : |(A.rank q.B : ℝ) / n - W.x| ≤ tol

/-- Single-size `Cerny.CaseASequence.SmallReturns`: few ordered returns and small losses
for returns of length `n^p` into the first chart. -/
structure SmallAt (A : DFA ι (Fin n)) (B : List ι) (p γ : ℝ) : Prop where
  count : Real.log ((A.orderedReturns B (powerBudget n p)).card : ℝ) ≤ (n : ℝ) ^ (1 - γ)
  loss : ∀ v : List ι, v.length ≤ powerBudget n p →
    (((A.rank B - (A.act (A.fullImage B) (v ++ B)).card : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - γ))

/-- The ratio `c₃ = 2^{-17}` of the window below `n^2` (Lemma 3.8): the window is
`[n^{2-40ξ}, n^{2-40 c₃ ξ}]`, which contains `[n^{2-40ξ}, n^{2-ξ/3000}]`. `Model.exclude`
takes `ζ = ξ/1000`, and `Four.early_size` reads the plateau at `2 - ξ/2000` and `2 - ξ/100`. -/
noncomputable def windowRatio : ℝ := 1 / 2 ^ 17

/-- Lemma 4.9(iv): coarse flatness of the profile below `n^2` against the image `Q a` of the
chart word, for `ξ/3000 ≤ u ≤ 30 ξ`. -/
def CoarseBelowTwo (A : DFA ι (Fin n)) (a : List ι) (ξ : ℝ) : Prop :=
  ∀ u : ℝ, ξ / 3000 ≤ u → u ≤ 30 * ξ →
    10 * ((A.rank a : ℝ) - A.rankR (powerBudget n (2 - u)) + 1) ≤ A.rank a ∧
      99 / 100 * (A.rank a : ℝ) ≤ A.rankR (powerBudget n (2 - u))

/-- Single-size `Cerny.Rowan.First`: a chart word below `n^2` with a route, small route
deficit, and returns with loss at most `τ n`. -/
structure FirstAt (A : DFA ι (Fin n)) (x ξ τ tol : ℝ) where
  a : List ι
  G : Stat.Draw ι
  B : ℕ
  d : ℕ
  ρ : ℝ
  density : |(A.rank a : ℝ) / n - x| ≤ tol
  route : Rowan.Route A (A.fullImage a) G B d ρ
  room : (B : ℝ) ≤ (n : ℝ) ^ (2 - 10 * ξ)
  deficit : (d : ℝ) * (n : ℝ) ^ ξ ≤ A.rank a
  mix : ρ * (n : ℝ) ^ 4 ≤ 1
  returns : ∀ v : List ι, v.length ≤ powerBudget n (2 - ξ) →
    (((A.rank a - (A.act (A.fullImage a) (v ++ a)).card : ℕ) : ℝ) ≤ τ * n)
  short : a.length ≤ powerBudget n (2 - 20 * ξ)

/-- Single-size `Cerny.Rowan.Selector` with test cutoff `K`. -/
structure SelectorAt (A : DFA ι (Fin n)) (z θ tol : ℝ) (K : ℕ) where
  D : List ι
  density : |(A.rank D : ℝ) / n - z| ≤ tol
  length : (D.length : ℝ) ≤ (n : ℝ) ^ (3 - θ)
  tests : Rowan.Universal A D K

end Cerny.Effective
