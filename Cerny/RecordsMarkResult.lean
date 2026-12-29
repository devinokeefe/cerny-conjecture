module

public import Cerny.RecordsMarkIterate
public import Cerny.RecordsWeightResult
public import Cerny.PulseResult

/-! # G. Amplification and exclusion of the high ordered-count branch. -/

@[expose] public section
noncomputable section

namespace Cerny

universe u

variable {S : Sequence.{u}}

namespace Pulse

theorem Base.lists {P : CaseASequence S} {β z t u s : ℝ} (h : Base P β z u)
    (hβ : 0 < β) (hz : 0 < z) (_hu : z < 1) (ht : P.D.p < t) (ht' : t < u)
    (_hs : 0 < s) (hs' : s < 1) (hgap : s < β+z) : Lists P t s := by
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hz (sub_pos.mpr hgap))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx'
  exact (h.amplify hβ hs' h₁ ht ht' (by linarith only [h₂])).to_lists hx

theorem not_base (P : CaseASequence S) :
    ¬ ∃ β : ℝ, 0 < β ∧ ∀ z t ℓ : ℝ, 0 < z → P.D.p < t →
      P.D.q < ℓ → ℓ < 3 → t+z < ℓ → Base P β z t := by
  rintro ⟨β,hβ,h⟩
  apply no_amplifies P hβ
  intro z t u ℓ s hz hz' ht hu hq hr hzt hs hs' hgap
  exact (h z u ℓ hz (ht.trans hu) hq hr hzt).lists hβ hz hz' ht hu hs hs' hgap

end Pulse

theorem CaseASequence.no_large (P : CaseASequence S) {a : ℝ} : ¬ P.LargeReturns a :=
  fun g => Pulse.not_base P g.short_lists

end Cerny

