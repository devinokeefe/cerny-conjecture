module

public import Cerny.RecordsDrop
public import Cerny.RecordsFlat
public import Cerny.PhaseBound
public import Cerny.CorrectionBound

/-!
# Exclusion of a flat open rank profile

The phase and correction bounds use a common positive exponent chosen
before the size threshold. The record argument then leaves only a drop
strictly inside the open interval of exponents from two to three.
-/

public section

namespace Cerny

universe u

/-- The quantitative priced obstruction, with no rank-profile premise. -/
theorem pricedExclusion : PricedExclusion.{u} :=
  pricedExclusion_of_phase_and_correction phaseBound correctionBound

/-- A cubic record sequence cannot have one common limit at every rational
exponent strictly between two and three. -/
theorem caseBExclusion : CaseBExclusion.{u} :=
  caseBExclusion_of_pricedExclusion pricedExclusion

/-- Failure of the uniform bound gives a strict interior drop. -/
theorem profileDrop_of_not_uniformSubcubic (h : ¬ UniformSubcubic.{u}) :
    ∃ S : Sequence.{u}, Nonempty S.ProfileDrop :=
  exists_profile_drop h caseBExclusion

/-- Sufficiency of excluding the remaining branch. -/
theorem uniformSubcubic_of_no_profileDrop
    (h : ∀ S : Sequence.{u}, S.ProfileDrop → False) : UniformSubcubic.{u} := by
  by_contra hn
  obtain ⟨S, ⟨d⟩⟩ := profileDrop_of_not_uniformSubcubic hn
  exact h S d

end Cerny
