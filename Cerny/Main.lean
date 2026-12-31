module

public import Cerny.Extremal
public import Cerny.FourTransferResult
public import Cerny.PhaseModelInsertion
public import Cerny.CaseAModelPrepared
public import Cerny.ModelResult
public import Cerny.RecordsModelResult
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# A uniform subcubic bound for synchronizing automata

The contradiction uses a single interpolation argument at all rank ratios.
The auxiliary reductions for particular ratios in Cerny.Theorems are
independent of this proof.

* uniformSubcubic bounds each minimum reset length.
* integerWordBound proves the statement written using only Lean core.
* exists_short_reset gives a word, with the size threshold chosen first.
* exists_short_reset_finite works without choosing an enumeration of the states.
* maxResetThreshold_isLittleO and tendsto_maxResetThreshold_div_cube
  state the conclusion for the extremal function of the manuscript.
-/

public section

open Asymptotics Filter
open scoped Topology

namespace Cerny

universe u v

/-- Uniform little-o of the cube, with no restriction on the alphabet size. -/
theorem uniformSubcubic : UniformSubcubic.{u} := by
  by_contra hn
  -- A flat rank profile is impossible. Keep the sequence with its first drop.
  obtain ⟨S, ⟨A⟩⟩ := caseASequence_of_not_uniformSubcubic hn
  -- The ordered counts give a chart below the quadratic length scale.
  obtain ⟨r⟩ := A.has_preTwo
  -- Transfer the count and apply the finite interpolation bound on this chart.
  exact Model.exclude Four.ordered_transfer Model.insertion Model.bound A r
    (Model.prepared A r)

/-- The integer formulation has no dependence on real analysis or on
the library's definitions in its statement. -/
theorem integerWordBound : IntegerWordBound :=
  uniformSubcubic_iff_integerWordBound.mp uniformSubcubic

/-- Direct word formulation. The existential hypothesis expresses synchronization
and the conclusion bounds the number of letters in a single common word. -/
theorem exists_short_reset :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
        (∃ w : List ι, ∀ x y, A.evalFrom x w = A.evalFrom y w) →
        ∃ w : List ι, (w.length : ℝ) ≤ ε * (n : ℝ) ^ 3 ∧
          ∀ x y, A.evalFrom x w = A.evalFrom y w := by
  intro ε hε
  obtain ⟨n₀, h⟩ := uniformSubcubic_iff_reset_word.mp uniformSubcubic.{u} ε hε
  refine ⟨n₀, fun n hn ι _ A hs => ?_⟩
  exact (h n hn ι A hs).imp fun _ hw => hw.symm

/-- The same word bound for a DFA on any finite state type. This is the
form to use when the states already have names in an application. -/
theorem exists_short_reset_finite :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (σ : Type v) [Fintype σ], n₀ ≤ Fintype.card σ →
      ∀ (ι : Type u) [Fintype ι] (A : DFA ι σ), A.Synchronizing →
        ∃ w : List ι, A.IsReset w ∧ (w.length : ℝ) ≤ ε * (Fintype.card σ : ℝ) ^ 3 :=
  uniformSubcubic_iff_reset_word_finite.mp uniformSubcubic

/-- The extremal form of Theorem 1.1, with the maximum over alphabet sizes
taken before passing to the limit in the number of states. -/
theorem maxResetThreshold_isLittleO :
    (fun n : ℕ => (maxResetThreshold n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ 3) :=
  uniformSubcubic_iff_max.mp uniformSubcubic

/-- Equivalently, the normalized worst-case reset threshold tends to zero. -/
theorem tendsto_maxResetThreshold_div_cube :
    Tendsto (fun n : ℕ => (maxResetThreshold n : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 0) :=
  maxResetThreshold_isLittleO.tendsto_div_nhds_zero

/-- The optimal asymptotic cubic coefficient is exactly zero. -/
theorem limsup_maxResetThreshold_div_cube :
    limsup (fun n : ℕ => (maxResetThreshold n : ℝ) / (n : ℝ) ^ 3) atTop = 0 :=
  tendsto_maxResetThreshold_div_cube.limsup_eq

end Cerny
