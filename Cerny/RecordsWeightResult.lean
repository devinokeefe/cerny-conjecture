module

public import Cerny.RecordsWeightCalibration
public import Cerny.PhaseDiffuseResult
public import Cerny.PhaseWeightBase

/-! # G. Many early transformation maps restrict every short list. -/

@[expose] public section
noncomputable section

namespace Cerny.CaseASequence.LargeReturns

open Filter Stat Weight

universe u

variable {S : Sequence.{u}} {P : CaseASequence S} {a : ℝ}

theorem short_lists (g : P.LargeReturns a) :
    ∃ β : ℝ, 0 < β ∧ ∀ z t ℓ : ℝ, 0 < z → P.D.p < t →
      P.D.q < ℓ → ℓ < 3 → t+z < ℓ → Pulse.Base P β z t := by
  obtain ⟨β,b,hβ,hb,hp,hg⟩ := g.diffuse_fixed
  refine ⟨β/2,half_pos hβ,?_⟩
  intro z t ℓ hz ht hq hr hgap
  obtain ⟨z',hz',hgap'⟩ := exists_between (show z < ℓ - t by linarith only [hgap])
  obtain ⟨c,s,hc,_,hs,hh⟩ := calibration P hβ hb hp ht hq hr (hz.trans hz')
    (by linarith only [hgap'])
  apply Weight.base P hβ hβ hb hp ht hz hz' hc hs
  filter_upwards [hg P.D.k (le_trans (by decide : 1 ≤ 2) P.D.two_le),hh] with i hi h
  obtain ⟨G,hG⟩ := hi
  exact ⟨G,hG,h _ hG.toRoute⟩

end Cerny.CaseASequence.LargeReturns

