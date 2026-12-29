module

public import Cerny.RecordsIteration

/-!
# S1. Maximum physical loss on returns ending in the chart word
-/

@[expose] public section

noncomputable section

namespace DFA

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] (A : DFA α σ)
    {B v : List α} {H K d : ℕ}

/-- A physical return with prefix v has total length at most 2H. -/
def returnRealizes (B : List α) (H d : ℕ) : Prop :=
  ∃ v : List α, (v ++ B).length ≤ 2 * H ∧
    A.rank B - (A.act (A.fullImage B) (v ++ B)).card = d

/-- This has value zero if even B is too long. -/
def activeLoss (B : List α) (H : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (A.returnRealizes B H) (A.rank B)

theorem activeLoss_le (B : List α) (H : ℕ) : A.activeLoss B H ≤ A.rank B := by
  classical
  exact Nat.findGreatest_le _

theorem le_activeLoss (hv : (v ++ B).length ≤ 2 * H) :
    A.rank B - (A.act (A.fullImage B) (v ++ B)).card ≤ A.activeLoss B H := by
  classical
  unfold activeLoss
  exact Nat.le_findGreatest (Nat.sub_le _ _) ⟨v, hv, rfl⟩

theorem activeLoss_realized (hb : B.length ≤ H) :
    ∃ v : List α, (v ++ B).length ≤ 2 * H ∧
      A.rank B - (A.act (A.fullImage B) (v ++ B)).card = A.activeLoss B H := by
  classical
  have hr : A.returnRealizes B H
      (A.rank B - (A.act (A.fullImage B) ([] ++ B)).card) :=
    ⟨[], by rw [List.nil_append]; omega, rfl⟩
  exact Nat.findGreatest_spec (Nat.sub_le _ _) hr

theorem activeLoss_mono (hb : B.length ≤ H) (hh : H ≤ K) :
    A.activeLoss B H ≤ A.activeLoss B K := by
  obtain ⟨v, hv, he⟩ := A.activeLoss_realized hb
  rw [← he]
  exact A.le_activeLoss (by omega)

/-- S1.8. Appending B after a minimizing word through H gives an
admissible return, with at least the indicated rank loss. -/
theorem activeLoss_lower (hb : B.length ≤ H) :
    (A.rank B : ℝ) - A.rankR H ≤ (A.activeLoss B H : ℝ) := by
  obtain ⟨v, hv, he⟩ := A.exists_minRank H
  have hsub : (A.act (A.fullImage B) (v ++ B)).card ≤ A.minRank H :=
    (Finset.card_le_card (A.act_subset_fullImage _ _)).trans
      ((A.rank_append_le_left _ _).trans_eq he)
  have hl : (v ++ B).length ≤ 2 * H := by rw [List.length_append]; omega
  have hh := A.le_activeLoss hl
  rw [rankR, sub_le_iff_le_add]
  exact_mod_cast (by omega : A.rank B ≤ A.activeLoss B H + A.minRank H)

/-- S1.9. Prefixing B charges at most one more copy of H. -/
theorem activeLoss_upper (hb : B.length ≤ H) :
    (A.activeLoss B H : ℝ) ≤ (A.rank B : ℝ) - A.rankR (3 * H) := by
  obtain ⟨v, hv, he⟩ := A.activeLoss_realized hb
  have hfit : (B ++ (v ++ B)).length ≤ 3 * H := by rw [List.length_append]; omega
  have hlo := A.minRank_le hfit
  rw [rank, fullImage_append] at hlo
  have h₀ := A.card_act_le (A.fullImage B) (v ++ B)
  change (A.act (A.fullImage B) (v ++ B)).card ≤ A.rank B at h₀
  rw [rankR, le_sub_iff_add_le]
  exact_mod_cast (by omega : A.activeLoss B H + A.minRank (3 * H) ≤ A.rank B)

end DFA
