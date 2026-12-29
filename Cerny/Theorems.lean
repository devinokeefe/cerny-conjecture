module

public import Cerny.CaseAObservation
public import Cerny.CaseAOrdered
public import Cerny.CaseALargeSupport
public import Cerny.CaseALow
public import Cerny.CaseATreeResult
public import Cerny.ThreePulseResult
public import Cerny.RatioTwoFinal
public import Cerny.CorrectionScaleResult
public import Cerny.FourTransferResult
public import Cerny.PhaseModelInsertion
public import Cerny.CaseAModelPrepared
public import Cerny.ModelResult
public import Cerny.RecordsModelResult

/-!
# Unrestricted subcubic reset bound

The intermediate reductions below record the earlier branch arguments.
The final proof of `uniformSubcubic` uses one interpolation argument for all
ratios. `exists_short_reset` states the result directly with word evaluation.
-/

public section

namespace Cerny

universe u

/-- A counterexample yields a routed chart at the true first endpoint
with one subsequence for all real loss exponents. -/
theorem uniformSubcubic_of_no_routed_profile
    (exclude : ∀ (S : Sequence.{u}) (D : S.ProfileDrop)
      (ρ : ℝ) (q : (j : ℕ) → Scale.Point (S.Letter j)) (i : ℕ → ℕ) (α : ℝ → ℝ),
      Scale.Routed D.extended q ρ → Scale.TimeProfile D.extended q ρ i α → False) :
    UniformSubcubic.{u} := by
  apply uniformSubcubic_of_no_profileDrop
  intro S D
  obtain ⟨ρ, q, i, α, hr, ht⟩ := Scale.physical_times D.extended
  exact exclude S D ρ q i α hr ht

/-- S2 reduction. Choose the observation exponent after the profile.
The exclusion must hold on every further subsequence. -/
theorem uniformSubcubic_of_no_firstObservation
    (exclude : ∀ (S : Sequence.{u}) (A : CaseASequence S), ∃ a δ h : ℝ,
      a < A.D.x ∧ 0 < δ ∧ 2 + 2 * δ ≤ h ∧ h + 2 * δ ≤ A.D.p ∧
      ∀ (φ : ℕ → ℕ) (hφ : StrictMono φ), FirstObservation (A.subseq hφ) a δ h → False) :
    UniformSubcubic.{u} := by
  by_contra hn
  obtain ⟨S, ⟨A⟩⟩ := caseASequence_of_not_uniformSubcubic hn
  obtain ⟨a, δ, h, ha, hd, hl, hu, he⟩ := exclude S A
  obtain ⟨φ, hφ, ⟨O⟩⟩ := A.observe ha hd hl hu
  exact he φ hφ O

/-- G and L are exhaustive after selecting the physical loss profile.
Both hypotheses refer to the same definition of an ordered return. -/
theorem uniformSubcubic_of_ordered_branches
    (large : ∀ (S : Sequence.{u}) (A : CaseASequence S) (p : ℝ),
      A.LargeReturns p → False)
    (small : ∀ (S : Sequence.{u}) (A : CaseASequence S) (p γ : ℝ),
      A.SmallReturns p γ → False) : UniformSubcubic.{u} := by
  by_contra hn
  obtain ⟨S, ⟨A⟩⟩ := caseASequence_of_not_uniformSubcubic hn
  obtain ⟨p, hp, hu⟩ := exists_between A.D.left_lt
  rcases A.ordered_dichotomy hp hu with hg | ⟨φ, hφ, γ, hl⟩
  · exact large S A p hg
  · exact small (S.subseq φ hφ) (A.subseq hφ) p γ hl

/-- In the low-count branch there is a pre-two chart, a common selector
and a uniform bound on the missing support. Both remaining exclusions
are stated on the same sequence as their ordered-count hypothesis. -/
theorem uniformSubcubic_of_supported_branches
    (large : ∀ (S : Sequence.{u}) (A : CaseASequence S) (p : ℝ),
      A.LargeReturns p → False)
    (low : ∀ (S : Sequence.{u}) (A : CaseASequence S) (p γ : ℝ),
      A.SmallReturns p γ → A.PreTwo → False) : UniformSubcubic.{u} := by
  refine uniformSubcubic_of_ordered_branches large ?_
  intro S A p γ h
  obtain ⟨f⟩ := h.preTwo
  exact low S A p γ h f

/-- After exclusion of G, a counterexample supplies the ordered bounds at
every fixed interior exponent on its original sequence. The integer k
below compares the first and last open densities above two. The pre-two
ratio is the product j*k and may be larger. -/
theorem uniformSubcubic_of_large_support
    (low : ∀ (S : Sequence.{u}) (A : CaseASequence S) (c : A.PreTwo),
      3 ≤ A.D.k → 3 ≤ c.j * A.D.k →
      (∀ p : ℝ, 2 < p → p < A.D.p → ∃ γ : ℝ, A.SmallReturns p γ) → False) :
    UniformSubcubic.{u} := by
  by_contra hn
  obtain ⟨S, ⟨A⟩⟩ := caseASequence_of_not_uniformSubcubic hn
  obtain ⟨c⟩ := A.has_preTwo
  have hk := RatioTwo.exclude A
  have hmul := Nat.mul_le_mul_right A.D.k c.one
  rw [one_mul] at hmul
  exact low S A c hk (hk.trans hmul) fun _ hp hu => A.small_returns hp hu


/-- The branch with pre-two ratio three must have j=1, so the
first open chart and the pre-two chart have the same density.
The marker construction and probe use that same sequence. -/
theorem uniformSubcubic_of_preTwo_ge_four
    (low : ∀ (S : Sequence.{u}) (A : CaseASequence S) (c : A.PreTwo),
      3 ≤ A.D.k → 4 ≤ c.j * A.D.k →
      (∀ p : ℝ, 2 < p → p < A.D.p → ∃ γ : ℝ, A.SmallReturns p γ) → False) :
    UniformSubcubic.{u} := by
  apply uniformSubcubic_of_large_support
  intro S A c hk hm hsmall
  by_cases h : 4 ≤ c.j * A.D.k
  · exact low S A c hk h hsmall
  have hj : c.j = 1 := by
    have hj := c.one
    have h₁ := Nat.mul_le_mul_left c.j hk
    omega
  rw [hj,one_mul] at hm h
  exact Triple.no_markerBase A
    (Triple.marker_base_of_three A c (by omega) hj)

/-- Uniform little-o of the cube, with no restriction on the alphabet size. -/
theorem uniformSubcubic : UniformSubcubic.{u} := by
  by_contra hn
  obtain ⟨S, ⟨A⟩⟩ := caseASequence_of_not_uniformSubcubic hn
  obtain ⟨r⟩ := A.has_preTwo
  exact Model.exclude Four.ordered_transfer Model.insertion Model.bound A r (Model.prepared A r)

/-- Direct word formulation. The existential hypothesis expresses synchronization
and the conclusion bounds the number of letters in a single common word. -/
theorem exists_short_reset :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
        (∃ w : List ι, ∀ x y, A.evalFrom x w = A.evalFrom y w) →
        ∃ w : List ι, (w.length : ℝ) ≤ ε * (n : ℝ) ^ 3 ∧
          ∀ x y, A.evalFrom x w = A.evalFrom y w := by
  intro ε hε
  obtain ⟨n₀, h⟩ := uniformSubcubic.{u} ε hε
  refine ⟨n₀, ?_⟩
  intro n hn ι _ A hs
  obtain ⟨w, hw, he⟩ := A.exists_shortest_reset hs
  exact ⟨w, by rw [he]; exact h n hn ι A hs, hw⟩

end Cerny
