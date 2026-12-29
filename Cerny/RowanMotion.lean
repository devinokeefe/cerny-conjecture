module

public import Cerny.RowanFloor

/-!
# Rowan (4) and (5). Events and motion at a marked label

The exceptional set can include every state outside the original chart,
since the reference row is zero there. Motion is witnessed by comparing
the actual fresh row against the integer count of origins in U.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan.Floor

open Stat Finset

variable {ι : Type*} {n C : ℕ} {A : DFA ι (Fin n)}
    {Y U : Finset (Fin n)} {G : Draw ι} {p : Fin n → ℝ}
    {c D ρ B v : ℝ} (f : Floor A Y U G p C c D ρ)

include f

theorem outside_chance (H : Finset (Fin n)) (x : Fin n) :
    G.law.prob (fun i => A.evalFrom x (G.word i) ∈ H ∪ (univ \ Y)) ≤
      ((H.card : ℝ) + D) / Y.card + ρ := by
  have hp : ∑ y, p y * flag (y ∈ H ∪ (univ \ Y)) ≤ (H.card : ℝ) + D := by
    have ht : ∑ y, flag (y ∈ H) = (H.card : ℝ) := by
      calc
        _ = ∑ y ∈ H, flag (y ∈ H) := by
          symm
          exact sum_subset (subset_univ H) fun _ _ hz => flag_of_false hz
        _ = ∑ _ ∈ H, (1 : ℝ) := sum_congr rfl fun _ hz => flag_of_true hz
        _ = _ := by simp
    rw [← ht]
    apply le_trans _ (add_le_add le_rfl f.close)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y _
    by_cases hy : y ∈ H
    · rw [flag_of_true (mem_union_left _ hy), mul_one, flag_of_true hy]
      linarith only [le_abs_self (p y - flag (y ∈ U)), flag_le_one (y ∈ U)]
    · rw [flag_of_false hy, zero_add]
      by_cases hY : y ∈ Y
      · have hn : y ∉ H ∪ (univ \ Y) := by simp [hY, hy]
        rw [flag_of_false hn, mul_zero]
        exact abs_nonneg _
      · rw [f.outside y (fun hu => hY (f.subset hu)), zero_mul]
        exact abs_nonneg _
  have hu := (abs_le.mp (f.event (fun y => y ∈ H ∪ (univ \ Y)) x)).2
  exact (sub_le_iff_le_add'.mp hu).trans (add_le_add
    (div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)) le_rfl)

omit f in
theorem row_integer (A : DFA ι (Fin n)) (U : Finset (Fin n)) (w : List ι) (y : Fin n) :
    ∃ k : ℕ, A.pushRow w (fun x => flag (x ∈ U)) y = k := by
  refine ⟨(A.hits U w {y}).card, ?_⟩
  rw [row_flags, ← A.sum_flag_hits]
  simp only [mem_singleton]
  calc
    _ = ∑ x ∈ U, flag (x ∈ U) * flag (A.evalFrom x w = y) := by
      symm
      apply sum_subset (subset_univ U)
      intro x _ hx
      rw [flag_of_false hx, zero_mul]
    _ = _ := sum_congr rfl fun x hx => by rw [flag_of_true hx, one_mul]

theorem fresh_error (w : List ι) (y : Fin n) (hy : A.pushRow w p y ≤ B)
    (hB : 0 ≤ B) (hρ : 0 ≤ ρ) :
    G.law.mean (fun i => |A.pushRow (G.word i ++ w) p y -
      A.pushRow (G.word i ++ w) (fun x => flag (x ∈ U)) y|) ≤
        D * (B / Y.card + ρ) := by
  let a := fun x => |p x - flag (x ∈ U)|
  let r := fun x i => flag (A.evalFrom x (G.word i ++ w) = y)
  have hi (i : G.Ω) : |A.pushRow (G.word i ++ w) p y -
      A.pushRow (G.word i ++ w) (fun x => flag (x ∈ U)) y| ≤ ∑ x, a x * r x i := by
    rw [row_flags, row_flags, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans_eq
    apply sum_congr rfl
    intro x _
    rw [← sub_mul, abs_mul, abs_of_nonneg (flag_nonneg _)]
  apply (G.law.mean_mono hi).trans
  rw [G.law.mean_sum univ (fun x i => a x * r x i)]
  apply le_trans _ (mul_le_mul_of_nonneg_right f.close (by positivity : 0 ≤ B / Y.card + ρ))
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [G.law.mul_mean]
  have hu := (abs_le.mp (f.fresh w x y)).2
  exact mul_le_mul_of_nonneg_left
    ((sub_le_iff_le_add'.mp hu).trans (add_le_add
      (div_le_div_of_nonneg_right hy (Nat.cast_nonneg _)) le_rfl)) (abs_nonneg _)

theorem marked_motion (w : List ι) (y : Fin n) (hy : Mark B v (A.pushRow w p) y)
    (hv : 0 ≤ v) (hρ : 0 ≤ ρ) :
    c * v - D * (B / Y.card + ρ) ≤
      G.law.mean (fun i => |A.pushRow (G.word i ++ w) p y - A.pushRow w p y|) := by
  have h (i : G.Ω) :
      c * v ≤ |A.pushRow (G.word i ++ w) p y - A.pushRow w p y| +
        |A.pushRow (G.word i ++ w) p y -
          A.pushRow (G.word i ++ w) (fun x => flag (x ∈ U)) y| := by
    obtain ⟨k, hk⟩ := row_integer A U (G.word i ++ w) y
    rw [hk, abs_sub_comm (A.pushRow (G.word i ++ w) p y) (A.pushRow w p y)]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (f.row_floor w y hy.1) hv).trans
      ((hy.2.2 k).trans (abs_sub_le _ _ _))
  rw [sub_le_iff_le_add]
  have hm := G.law.le_mean h
  rw [G.law.mean_add] at hm
  exact hm.trans (add_le_add le_rfl (f.fresh_error w y hy.2.1 (hy.1.le.trans hy.2.1) hρ))

end Cerny.Rowan.Floor
