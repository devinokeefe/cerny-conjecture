module

public import Cerny.PhaseActive
public import Cerny.RecordsGrid

/-!
# S1. Comparing actual physical losses on two time scales
-/

@[expose] public section

namespace DFA

open Cerny.RankGrowth

variable {α : Type*} {n k i H₀ H₁ H₂ T : ℕ} {B : List α} {s : ℕ → ℕ}
    (A : DFA α (Fin n))

/-- S1.10. Every larger horizon retains the reference loss. -/
theorem reference_loss (h : Selected A s k i H₀ T B) (ht : T ≤ H₀) (h₀ : H₀ ≤ H₁) :
    A.rankR T - A.rankR H₀ ≤ A.activeLoss B H₁ := by
  rw [← h.optimal]
  exact (sub_le_sub_left (A.rankR_antitone h₀) _).trans
    (A.activeLoss_lower (h.short.trans (ht.trans h₀)))

/-- S1.11. The cost per lost state can increase by at most a fixed
factor inside one physical interval. Both losses use actual returns. -/
theorem compare_loss (h : Selected A s k i H₀ T B) (ht : T ≤ H₀)
    (hd : 20 ≤ A.rankR T - A.rankR H₀) (h₀ : H₀ ≤ H₁) (h₁ : H₁ ≤ H₂)
    (hs : 64 * (A.rankR (s 0) - A.rankR H₂) ≤ A.rankR H₂ / 2) :
    (A.activeLoss B H₁ : ℝ) * H₂ ≤ 40 * (A.activeLoss B H₂ : ℝ) * H₁ := by
  have hb := h.short.trans (ht.trans h₀)
  have hm : (A.activeLoss B H₁ : ℝ) ≤ A.activeLoss B H₂ :=
    Nat.cast_le.mpr (A.activeLoss_mono hb h₁)
  by_cases hclose : H₂ ≤ 3 * H₁
  · have hh : (H₂ : ℝ) ≤ 40 * (H₁ : ℝ) :=
      by exact_mod_cast (show H₂ ≤ 40 * H₁ by omega)
    rw [mul_comm (40 : ℝ), mul_assoc]
    exact mul_le_mul hm hh (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpos : 0 < (H₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase := A.reference_loss h ht h₀
  have h₁' := A.activeLoss_upper hb
  have h₂' := A.activeLoss_lower (hb.trans h₁)
  rw [h.optimal] at h₁' h₂'
  have htrans := h.transfer _ (h₀.trans h₁) hs (3 * H₁) (by omega) (by omega)
  push_cast at htrans
  have hc : (3 / 4 : ℝ) * A.activeLoss B H₁ ≤
      10 * (A.rankR T - A.rankR H₂) * (3 * H₁) / H₂ := by
    linarith only [htrans, hbase, h₁', hd]
  have hmul := (le_div_iff₀ hpos).mp hc
  linarith only [hmul, mul_le_mul_of_nonneg_right h₂' (Nat.cast_nonneg (α := ℝ) H₁)]

end DFA
