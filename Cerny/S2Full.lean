module

public import Cerny.S2Coverage
public import Cerny.RecordsGraph
public import Cerny.RecordsObservationMargins

/-!
# S2. Assembly of the full physical chart

The statistical price, co-occurrence threshold and degree factor are
chosen before the target accuracy and selector-cost exponent.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Cerny.Stat

universe u

variable {S : Sequence.{u}} {α δ x h P y : ℝ} {F : Family S α δ x}
    {L : (i : ℕ) → List (List (S.Letter i))} {j : ℕ}

/-- S2.34. Uniform sparse observations on full physical images. -/
theorem Certificate.coverage (z : Certificate F P y L)
    (hf : F.Physical h) (hj : 1 ≤ j) (hx : x = (j : ℝ) * y) :
    ∃ c D : ℝ, Coverage F j P c D := by
  obtain ⟨a, κ, ha, hκ, hfloor⟩ := z.floor hj hx
  obtain ⟨c, hc, hgraph⟩ := z.initial_graph hj hx
  obtain ⟨D, hD, hU⟩ := hgraph κ hκ
  obtain ⟨_, _, _, _, hrec⟩ := F.bounds
  refine ⟨c * a, (1 + D) / a, hj, z.price, mul_pos hc ha, by positivity, ?_⟩
  intro ε η he hη
  obtain ⟨τ, K₀, hτ, hk, hmargin⟩ := hfloor ε he
  filter_upwards [hrec, hU, hmargin, hf.observe_margins z.price hτ hη K₀]
    with i hr hg hm hl
  obtain ⟨ℓ, hℓ⟩ := hl
  obtain ⟨hq, hqa, hqr, hmiss⟩ := hm
  exact (F.chart i).lift_mask hr.2.1 (z.optimal i) hg hℓ z.price hc hD hτ ha hk hq hqa hqr hmiss

/-- S2.35. The integer found by calibration is at least two.
All the masks and the optimal lists use the same sequence. -/
theorem Certificate.full_chart (z : Certificate F P y L) (hf : F.Physical h) (hh : h < 3) :
    ∃ (j : ℕ) (c D : ℝ), 2 ≤ j ∧ x = (j : ℝ) * y ∧ Coverage F j P c D := by
  obtain ⟨j, hj, hx⟩ := z.integer
  obtain ⟨c, D, hg⟩ := z.coverage hf hj hx
  exact ⟨j, c, D, hg.two hf hh, hx, hg⟩

end Cerny.Stat
