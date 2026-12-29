module

public import Cerny.CaseALargeSupport
public import Cerny.RecordsMarkResult

/-!
# Low count at every fixed interior exponent

If a fixed exponent has no eventual margin, select the bad indices
with a decreasing sequence of margins. Both alternatives in the
ordered dichotomy are impossible on that subsequence.
-/

@[expose] public section
noncomputable section

namespace Cerny.CaseASequence

open Filter
open scoped Topology

universe u

variable {S : Sequence.{u}} (A : CaseASequence S)

theorem small_returns {p : ℝ} (hp : 2 < p) (hu : p < A.D.p) :
    ∃ γ : ℝ, A.SmallReturns p γ := by
  by_contra h
  let good := fun (γ : ℝ) (i : ℕ) =>
    A.returnLog p i ≤ (S.n i : ℝ) ^ (1 - γ) ∧
      ∀ v : List (S.Letter i), v.length ≤ powerBudget (S.n i) p →
        (((S.A i).rank (A.q i).B -
          ((S.A i).act ((S.A i).fullImage (A.q i).B) (v ++ (A.q i).B)).card : ℕ) : ℝ)
          ≤ (S.n i : ℝ) ^ (1 - γ)
  let ε := fun k : ℕ => 1 / ((k:ℝ)+1)
  have bad (k : ℕ) : ∃ᶠ i in atTop, ¬ good (ε k) i := by
    intro hf
    exact h ⟨ε k, hp, hu, by unfold ε; positivity, hf.mono fun _ hi => not_not.mp hi⟩
  obtain ⟨φ, hφ, hf⟩ := extraction_forall_of_frequently bad
  let B := A.subseq hφ
  rcases B.ordered_dichotomy hp hu with hlarge | ⟨ψ, hψ, γ, hsmall⟩
  · exact B.no_large hlarge
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j, hj, hε⟩ := (hsmall.bound.and
    ((ht.comp hψ.tendsto_atTop).eventually (gt_mem_nhds hsmall.positive))).exists
  have hpow := Real.rpow_le_rpow_of_exponent_le (S.real_size_one (φ (ψ j)))
    (sub_le_sub_left (show ε (ψ j) ≤ γ from hε.le) 1)
  exact hf (ψ j) ⟨hj.1.trans hpow, fun v hv => (hj.2 v hv).trans hpow⟩

theorem has_preTwo : Nonempty A.PreTwo := by
  obtain ⟨p, hp, hu⟩ := exists_between A.D.left_lt
  obtain ⟨γ, h⟩ := A.small_returns hp hu
  exact h.preTwo

end Cerny.CaseASequence
