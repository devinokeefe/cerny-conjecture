module

public import Cerny.Main
public import Cerny.Effective.Gauge

/-!
# The rank profile at one size

O'Keefe's proof reads the rank profile `h ↦ minRank(n^h)/n` through limits along a
subsequence (`Cerny.Sequence.exists_rank_profile`) and takes plateaux, integer
ratios and a fixed price from the limit. At one size `n` the same
information comes from the finite plateau lemma in `Cerny/Effective/C1/`: flat lengths have
near-integer rank ratios (his finite `Cerny.Sequence.normalized_witness`), so the profile is
close to a step function with few steps, and nested pigeonhole gives transition-free windows
near both ends. This file defines the profile `prof` and the plateau count `levels`.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny

universe u

/-- Rank density at the length `⌊n^h⌋`. -/
noncomputable def prof {ι : Type u} {n : ℕ} (A : DFA ι (Fin n)) (h : ℝ) : ℝ :=
  A.rankR (powerBudget n h) / n

/-- A bound for the number of plateaux at density at least `ζ`, plus one. -/
noncomputable def levels (ζ : ℝ) : ℕ := Nat.log 2 ⌊1 / ζ⌋₊ + 1

end Cerny.Effective
