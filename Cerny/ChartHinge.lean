module

public import Cerny.ChartCap

/-!
# Case B, Part 6.4. A one-sided convex penalty

The hinge at 1+τ has a supporting slope of zero throughout the
retained interval. Its tangent difference pays for high readings there.
No strict convexity or derivatives are needed.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

def hinge (τ x : ℝ) : ℝ := max 0 (x - 1 - τ)

def slope (τ x : ℝ) : ℝ := if 1 + τ < x then 1 else 0

def gap (τ x y : ℝ) : ℝ := hinge τ x - hinge τ y - slope τ y * (x - y)

theorem hinge_nonneg (τ x : ℝ) : 0 ≤ hinge τ x := le_max_left _ _

theorem hinge_le {τ : ℝ} (ht : 0 ≤ τ) (x : ℝ) :
    2 * hinge τ x ≤ |x - 1| + x - 1 := by
  have h := abs_le.mp (le_refl |x - 1|)
  unfold hinge
  rcases le_total 0 (x - 1 - τ) with h0|h0
  · rw [max_eq_right h0]
    linarith only [h.2, ht]
  · rw [max_eq_left h0]
    linarith only [h.1]

theorem gap_nonneg (τ x y : ℝ) : 0 ≤ gap τ x y := by
  unfold gap slope hinge
  split
  · next h =>
      rw [max_eq_right (show 0 ≤ y - 1 - τ by linarith), one_mul]
      linarith only [le_max_right (0 : ℝ) (x - 1 - τ)]
  · next h =>
      rw [max_eq_left (show y - 1 - τ ≤ 0 by linarith), zero_mul]
      linarith only [le_max_left (0 : ℝ) (x - 1 - τ)]

theorem gap_of_low {τ x y : ℝ} (hy : y ≤ 1 + τ) : gap τ x y = hinge τ x := by
  have hs : slope τ y = 0 := ite_eq_right (not_lt.mpr hy)
  have hh : hinge τ y = 0 := max_eq_left (by linarith only [hy])
  simp [gap, hs, hh]

theorem neg_slope_le (τ x y : ℝ) :
    -(slope τ y * (x - y)) ≤ |x - y| := by
  unfold slope
  split
  · rw [one_mul]
    exact neg_le_abs _
  · rw [zero_mul, neg_zero]
    exact abs_nonneg _

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] (A : DFA α σ)

def penalty (τ : ℝ) (m : σ → ℝ) (v : List α) : ℝ :=
  ∑ y, hinge τ (A.pushRow v m y)

def objective (τ p : ℝ) (m : σ → ℝ) (v : List α) : ℝ :=
  (A.rank v : ℝ) - penalty A τ m v + 3 * (p * v.length)

theorem penalty_nonneg (τ : ℝ) (m : σ → ℝ) (v : List α) : 0 ≤ penalty A τ m v :=
  Finset.sum_nonneg (fun _ _ => hinge_nonneg _ _)

theorem push_zero {m : σ → ℝ} {v : List α} {y : σ} (hy : y ∉ A.fullImage v) :
    A.pushRow v m y = 0 := by
  rw [DFA.pushRow_apply]
  exact Finset.sum_eq_zero (fun x _ => ite_eq_right
    (fun h => hy (A.mem_fullImage.mpr ⟨x, h⟩)))

theorem sum_push_image (m : σ → ℝ) (v : List α) :
    ∑ y ∈ A.fullImage v, A.pushRow v m y = ∑ x, m x :=
  (Finset.sum_subset (Finset.subset_univ _) (fun _ _ hy => push_zero A hy)).trans
    (A.pushRow_sum v m)

theorem penalty_le {τ : ℝ} (ht : 0 ≤ τ) (m : σ → ℝ) (v : List α) :
    2 * penalty A τ m v ≤
      ∑ y ∈ A.fullImage v, |A.pushRow v m y - 1| + (∑ x, m x) - A.rank v := by
  have hpen : penalty A τ m v = ∑ y ∈ A.fullImage v, hinge τ (A.pushRow v m y) := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    rw [push_zero A hy, hinge]
    exact max_eq_left (by linarith only [ht])
  rw [hpen, Finset.mul_sum]
  apply (Finset.sum_le_sum (fun y _ => hinge_le ht (A.pushRow v m y))).trans_eq
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_push_image, Finset.sum_const,
    nsmul_eq_mul, mul_one, DFA.rank]

end Cerny.Chart
