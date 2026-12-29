module

public import Cerny.CorrectionMask

/-!
# S2(12). Turning total drift and pair costs into a sparse graph

One threshold on a weighted row sum enforces both the individual error
budget and a degree bound. No regularity of the joint law is assumed.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse

open Finset

variable {σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]

/-- A small total error plus a bounded pair charge ensures that after
deleting at most 9 times the error, every remaining label has at most
4H low-cohit partners. -/
theorem trim_graph (U : Finset σ) (t : FiniteLaw Ω) (T : Ω → Finset σ)
    (err : σ → ℝ) (W : σ → σ → ℝ) {j H : ℝ}
    (hj : 0 < j) (hH : 0 < H) (he : ∀ x, 0 ≤ err x) (hw : ∀ x y, 0 ≤ W x y)
    (hW : (∑ x, ∑ y, W x y) ≤ H * (∑ x, err x))
    (hc : ∀ x ∈ U, ∀ y ∈ U,
      1 ≤ j^2 * joint t T x y + err x + err y + W x y) :
    ∃ V ⊆ U, ((U \ V).card : ℝ) ≤ 9 * (∑ x, err x) ∧
      ∀ x ∈ V, ((graph V t T (1/(2*j^2)) x).card : ℝ) ≤ 4 * H := by
  classical
  let w := fun x => ∑ y, W x y
  let s := fun x => 8 * err x + w x / H
  let V := U.filter fun x => s x ≤ 1
  have hs : V ⊆ U := filter_subset _ _
  have hw' (x : σ) : 0 ≤ w x := sum_nonneg fun y _ => hw x y
  have he' (x : σ) : 0 ≤ s x :=
    add_nonneg (mul_nonneg (by norm_num) (he x)) (div_nonneg (hw' x) hH.le)
  have hV (x : σ) (hx : x ∈ V) : err x ≤ 1/8 ∧ w x ≤ H := by
    have ht := (mem_filter.mp hx).2
    unfold s at ht
    constructor
    · linarith only [ht, div_nonneg (hw' x) hH.le]
    · rw [← div_le_one hH]
      linarith only [ht, he x]
  refine ⟨V, hs, ?_, ?_⟩
  · have hw'' : (∑ x, w x) / H ≤ ∑ x, err x := by
      rw [div_le_iff₀ hH, mul_comm]
      exact hW
    calc
      _ = ∑ _x ∈ U \ V, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ U \ V, s x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
        exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hx, h.le⟩)
      _ ≤ ∑ x, s x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => he' x
      _ ≤ _ := by
        simp only [s, sum_add_distrib, ← mul_sum, div_eq_mul_inv, ← sum_mul] at hw'' ⊢
        linarith only [hw'']
  · intro x hx
    let J := graph V t T (1/(2*j^2)) x
    have hq (y : σ) (hy : y ∈ J) : 1 ≤ 4 * W x y := by
      obtain ⟨hy, _, hl⟩ := mem_graph.mp hy
      rw [lt_div_iff₀ (by positivity)] at hl
      linarith only [hl, hc x (hs hx) y (hs hy), (hV x hx).1, (hV y hy).1]
    calc
      _ = ∑ _y ∈ J, (1:ℝ) := by simp [J]
      _ ≤ ∑ y ∈ J, 4 * W x y := sum_le_sum hq
      _ ≤ 4 * w x := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hw x y)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hV x hx).2 (by norm_num)

end Cerny.Sparse
