module

public import Cerny.CaseAOrdered
public import Cerny.RowanResult
public import Cerny.RecordsStopFirst
public import Cerny.RecordsStopPhysical

/-! # L with a pre-two chart and a common selector -/

@[expose] public section
noncomputable section

namespace Cerny.CaseASequence

open Filter

universe u

variable {S : Sequence.{u}} (A : CaseASequence S)

structure CheapChart (S : Sequence.{u}) where
  x : ℝ
  ξ : ℝ
  positive : 0 < x
  margin : 0 < ξ
  small : ξ ≤ 1/4
  first : Rowan.First S x ξ

structure SupportedChart extends CheapChart S where
  j : ℕ
  one : 1 ≤ j
  above : x = j * A.D.x
  last : x = (j * A.D.k : ℕ) * A.D.z
  selector : Rowan.Selector S A.D.z
  all_large : ∀ s : Rowan.Selector S A.D.z, first.Large A.D s

theorem supported (f : CheapChart S) : Nonempty A.SupportedChart := by
  obtain ⟨j, s, hj, h₁, h₂, _⟩ := f.first.support A.D f.positive f.margin f.small
  exact ⟨⟨f, j, hj, h₁, h₂, s, f.first.large_support A.D f.positive f.margin f.small⟩⟩

theorem SupportedChart.large {A : CaseASequence S} (c : A.SupportedChart) :
    c.first.Large A.D c.selector := c.all_large c.selector

/-- The physical mixer also supplies the interval and the saved
return length on the very same chart as the large-support bound. -/
structure PreTwo extends A.SupportedChart where
  t : ℝ
  q : ℝ
  cheap : Rowan.Cheap S t
  below : t < q
  upper : q < 2
  interval : A.D.profile.ConstantOn q 2 x
  short : ∀ᶠ i in atTop, (first.a i).length ≤ powerBudget (S.n i) (2 - 20 * ξ)

theorem preTwo {t : ℝ} (c : Rowan.Cheap S t) : Nonempty A.PreTwo := by
  obtain ⟨q, x, _, ξ, hq, hu, hx, _, _, hr, hξ, hs, f, hf⟩ := c.first A.D
  obtain ⟨j, s, hj, h₁, h₂, _⟩ := f.support A.D hx hξ hs
  exact ⟨⟨⟨⟨x, ξ, hx, hξ, hs, f⟩, j, hj, h₁, h₂, s,
    f.large_support A.D hx hξ hs⟩, t, q, c, hq, hu, hr, hf⟩⟩

/-- L supplies every input to the stopped product, without extracting
a second subsequence or weakening the exponents for ordered returns. -/
theorem SmallReturns.preTwo {A : CaseASequence S} {p γ : ℝ}
    (h : A.SmallReturns p γ) : Nonempty A.PreTwo := by
  obtain ⟨t, ht⟩ := h.cheap
  exact A.preTwo ht

end Cerny.CaseASequence
