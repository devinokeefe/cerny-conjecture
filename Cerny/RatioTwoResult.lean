module

public import Cerny.RatioTwoBase
public import Cerny.RecordsWeightCalibration
public import Cerny.PulseResult

/-!
# Physical ratio two. Entry into marker amplification

The sparse route is fixed first. Its exponent sets the guaranteed
joint class size independently of the later price and list budgets.
The rank ratio in this result is D.k. No assumption on ordered
growth, the endpoint rank, or a pre-quadratic chart is used.
-/

@[expose] public section

namespace Cerny.RatioTwo

open Pulse

universe u

variable {S : Sequence.{u}} (P : CaseASequence S)

theorem base (hk : P.D.k = 2) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ z t ℓ : ℝ, 0 < z → P.D.p < t →
      P.D.q < ℓ → ℓ < 3 → t + z < ℓ → Base P β z t := by
  obtain ⟨b,hb,hp⟩ := exists_between P.D.left_lt
  obtain ⟨δ,hd,hroute⟩ := P.sparse_route hb hp
  obtain ⟨β,hβ,hβ'⟩ := exists_between (lt_min hd zero_lt_one)
  obtain ⟨hγ,hγ'⟩ := lt_min_iff.mp hβ'
  refine ⟨β,hβ,hγ',?_⟩
  intro z t ℓ hz ht hq hr hzt
  obtain ⟨w,hw,hw'⟩ := exists_between (show z < ℓ-t by linarith only [hzt])
  obtain ⟨c,s,_,_,hs,hcal⟩ := Weight.calibration P hd hb hp ht hq hr
    (hz.trans hw) (by linarith only [hw'])
  exact base_of_calibration P hk hd hγ hw hs hroute hcal

/-- Only the count-independent list amplification step is needed to pass
from the sparse support estimate to the physical pulse contradiction. -/
theorem exclude_of_lists
    (hlist : ∀ β z t u s : ℝ, Base P β z u → 0 < β → β < 1 → 0 < z → z < 1 →
      P.D.p < t → t < u → u < 3 → 0 < s → s < 1 → s < β+z → Lists P t s) :
    3 ≤ P.D.k := by
  by_contra hl
  obtain ⟨β,hβ,hβ',hbase⟩ := base P (by have := P.D.two_le; omega)
  apply no_amplifies P hβ
  intro z t u ℓ s hz hz' ht hu hq hr hzu hs hs' hgap
  exact hlist β z t u s (hbase z u ℓ hz (ht.trans hu) hq hr hzu) hβ hβ' hz hz'
    ht hu (by linarith only [hzu,hr,hz]) hs hs' hgap

end Cerny.RatioTwo
