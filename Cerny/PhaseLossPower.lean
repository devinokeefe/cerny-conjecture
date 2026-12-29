module

public import Cerny.PhaseCompare
public import Cerny.CorrectionScalePoint

/-!
# S1. Normalized logarithmic losses on a common physical chart
-/

@[expose] public section

noncomputable section

namespace DFA

variable {α σ : Type*} [Fintype σ] [DecidableEq σ]

theorem activeLoss_monotone (A : DFA α σ) (B : List α) : Monotone (A.activeLoss B) := by
  classical
  intro H K hk
  unfold activeLoss
  apply Nat.findGreatest_mono _ le_rfl
  rintro d ⟨v, hv, he⟩
  exact ⟨v, by omega, he⟩

end DFA

namespace Cerny.Scale.Point

open Real

variable {ι : Type*} {n : ℕ} (q : Point ι) (A : DFA ι (Fin n))

def logLoss (h : ℝ) : ℝ :=
  log (A.activeLoss q.B (powerBudget n h)) / log n

lemma logLoss_nonneg (h : ℝ) : 0 ≤ q.logLoss A h :=
  div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)

lemma logLoss_mono : Monotone (q.logLoss A) := by
  intro h k hle
  apply div_le_div_of_nonneg_right _ (log_natCast_nonneg _)
  have hn : 1 ≤ (n : ℝ) := by
    have := A.card_pos
    rw [Fintype.card_fin] at this
    exact_mod_cast (show 1 ≤ n from this)
  by_cases hzero : A.activeLoss q.B (powerBudget n h) = 0
  · rw [hzero, Nat.cast_zero, log_zero]
    exact log_natCast_nonneg _
  exact log_le_log (by positivity) (Nat.cast_le.mpr
    (A.activeLoss_monotone q.B (powerBudget_mono hn hle)))

lemma logLoss_le (h : ℝ) : q.logLoss A h ≤ 1 := by
  unfold logLoss
  by_cases hn : 1 < n
  · apply (div_le_one (log_pos (by exact_mod_cast hn : 1 < (n:ℝ)))).mpr
    by_cases hz : A.activeLoss q.B (powerBudget n h) = 0
    · rw [hz, Nat.cast_zero, log_zero]
      exact log_natCast_nonneg _
    have hc := (A.activeLoss_le q.B (powerBudget n h)).trans (A.rank_le_card _)
    rw [Fintype.card_fin] at hc
    exact log_le_log (by positivity) (Nat.cast_le.mpr hc)
  · have hp := A.card_pos
    rw [Fintype.card_fin] at hp
    simp [show n = 1 by omega]

lemma logLoss_mem (h : ℝ) : q.logLoss A h ∈ Set.Icc (0:ℝ) 1 :=
  ⟨q.logLoss_nonneg A h, q.logLoss_le A h⟩

end Cerny.Scale.Point
