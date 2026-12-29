module

public import Cerny.PhasePricedGrowth
public import Cerny.SelectorReady

/-!
# Case B, Parts 2–4. Uniform growth conclusion

The alphabet is finite. The lower cutoff for θ precedes the choice of
η. Only the eventual threshold for the number of states can depend on η.
-/

@[expose] public section

open Filter

namespace Cerny

universe u

/-- B.4.59. Every globally priced input in the stated range admits a
phase with explicitly sublinear logarithmic transformation count. -/
theorem phaseBound : PhaseBound.{u} := by
  intro α β hα hβ
  obtain ⟨θmin, η₀, ht, he, hsel⟩ := Phase.Scales.eventually_selector.{u} α β hα hβ
  refine ⟨θmin, η₀, ht, he, ?_⟩
  intro η hη hη'
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hsel η hη hη')
  refine ⟨n₀, ?_⟩
  intro n hn ι inst A P w h
  obtain ⟨θ, hθ, hθ', size, hp, hw, hr, S, d, c, hd, hc⟩ := hn₀ n hn ι A P w h
  exact ⟨θ, hθ, hθ', size.priced_growth rfl rfl (ht.le.trans hθ) h.one_le hp hw hr S
    h.strong h.sync hd hc h.opt⟩

end Cerny
