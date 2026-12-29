module

public import Cerny.ChartHinge

/-!
# Case B, Part 6.4. Local terminal estimates

A loss comparison is used only after w and only through cost 3E+1.
The exact terminal defect identity gives the full deviation for an
individual word. Taking means then controls the hinge penalty and the
length of an optimizer.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
  {A : DFA α σ} {R : Finset σ} {d : FiniteLaw Ω} {W : Ω → List α}
  {v w : List α} {p τ E : ℝ}

theorem sum_meanCounts (A : DFA α σ) (R : Finset σ) (d : FiniteLaw Ω) (W : Ω → List α) :
    ∑ y, meanCounts A R d W y = R.card := by
  unfold meanCounts
  rw [← d.mean_sum Finset.univ (fun y i => counts A R (W i) y)]
  simp only [counts_total, FiniteLaw.mean_const]

theorem meanCounts_defect (hW : ∀ i, p * (W i).length ≤ 1)
    (hloss : ∀ u : List α, p * u.length ≤ 3 * E + 1 →
      (R.card : ℝ) - (A.act R u).card ≤ p * u.length)
    (hv : p * v.length ≤ 3 * E) :
    (∑ y ∈ A.fullImage v, |A.pushRow v (meanCounts A R d W) y - 1|) ≤
      A.rank v - (R.card : ℝ) + 2 * (1 + p * v.length) := by
  have hword (i : Ω) :
      (∑ y ∈ A.fullImage v, |counts A R (W i ++ v) y - 1|) ≤
        A.rank v - (R.card : ℝ) + 2 * (1 + p * v.length) := by
    have hcost : p * (W i ++ v).length ≤ 1 + p * v.length := by
      rw [List.length_append, Nat.cast_add, mul_add]
      exact add_le_add (hW i) le_rfl
    have hle := (hloss _ (hcost.trans (by linarith only [hv]))).trans hcost
    rw [terminal_defect]
    linarith only [hle]
  rw [push_meanCounts]
  refine le_trans ?_ (d.mean_le hword)
  rw [d.mean_sum (A.fullImage v) (fun y i => |counts A R (W i ++ v) y - 1|)]
  apply Finset.sum_le_sum
  intro y _
  have h := d.abs_mean_le (fun i => counts A R (W i ++ v) y - 1)
  rwa [d.mean_sub, d.mean_const] at h

theorem terminal_estimates (hτ : 0 ≤ τ) (hW : ∀ i, p * (W i).length ≤ 1)
    (hloss : ∀ u : List α, p * u.length ≤ 3 * E + 1 →
      (R.card : ℝ) - (A.act R u).card ≤ p * u.length)
    (hv : p * v.length ≤ 3 * E) :
    (R.card : ℝ) - A.rank v ≤ 1 + p * v.length ∧
    penalty A τ (meanCounts A R d W) v ≤ 1 + p * v.length ∧
    (∑ y ∈ A.fullImage v, |A.pushRow v (meanCounts A R d W) y - 1|) ≤
      A.rank v - (R.card : ℝ) + 2 * (1 + p * v.length) := by
  have hdef := meanCounts_defect (d := d) hW hloss hv
  have hpen := penalty_le A hτ (meanCounts A R d W) v
  rw [sum_meanCounts] at hpen
  refine ⟨?_, by linarith only [hpen, hdef], hdef⟩
  obtain ⟨i⟩ := d.exists_sample
  have hcost : p * (W i ++ v).length ≤ 1 + p * v.length := by
    rw [List.length_append, Nat.cast_add, mul_add]
    exact add_le_add (hW i) le_rfl
  have hle := (hloss _ (hcost.trans (by linarith only [hv]))).trans hcost
  have hsub := (A.act_subset_fullImage R (W i ++ v)).trans (A.fullImage_append_subset _ _)
  exact (sub_le_sub_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) _).trans hle

end Cerny.Chart
