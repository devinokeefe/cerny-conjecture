module

public import Cerny.CodeChecks

/-!
# Case B, §§7.1 and 7.3. Deleting exceptional cells and origins

Every deleted cell charges at most the physical cap in labels. The
retained subset of the chart is independent of the supplied mask.
-/

@[expose] public section
noncomputable section

namespace Cerny.Cells

variable {σ ι Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype Ω]
    (F : Cells Ω σ ι)

/-- A draw is unusable at x if x is an exceptional origin or it enters
a deleted cell. -/
def fault (E : Ω → Finset σ) (I : Ω → Finset ι) (i : Ω) (x : σ) : Prop :=
  x ∈ E i ∨ ∃ t ∈ I i, F.hit i t x

variable {X Y : Finset σ} {E : Ω → Finset σ} {I : Ω → Finset ι}
    {d : FiniteLaw Ω} {D J : ℕ} {H δ : ℝ}

omit [Fintype σ] [DecidableEq σ] [Fintype Ω] in
theorem fault_mono {I' : Ω → Finset ι} {i : Ω} {x : σ} (hi : I i ⊆ I' i)
    (h : F.fault E I i x) : F.fault E I' i x :=
  h.imp_right (fun ⟨t, ht, hx⟩ => ⟨t, hi ht, hx⟩)

omit [Fintype Ω] in
theorem sum_fault_one (hE : ∀ i, (E i).card ≤ D)
    (hI : ∀ i, (I i).card ≤ J)
    (hH : 0 ≤ H) (hcap : ∀ i t, F.read i t (setRow X) ≤ H) (i : Ω) :
    ∑ x ∈ X, flag (F.fault E I i x) ≤ D + J * H := by
  have hx (x : σ) : flag (F.fault E I i x) ≤
      flag (x ∈ E i) + ∑ t ∈ I i, flag (F.hit i t x) := by
    have hn : 0 ≤ ∑ t ∈ I i, flag (F.hit i t x) :=
      Finset.sum_nonneg (fun _ _ => flag_nonneg _)
    by_cases h : F.fault E I i x
    · rw [flag_of_true h]
      rcases h with he | ⟨t, ht, hxt⟩
      · rw [flag_of_true he]
        exact le_add_of_nonneg_right hn
      · refine le_trans ?_ (le_add_of_nonneg_left (flag_nonneg _))
        have hl := Finset.single_le_sum (f := fun t => flag (F.hit i t x))
          (fun _ _ => flag_nonneg _) ht
        rwa [flag_of_true hxt] at hl
    · rw [flag_of_false h]
      exact add_nonneg (flag_nonneg _) hn
  refine (Finset.sum_le_sum (fun x _ => hx x)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  apply add_le_add
  · have he (x : σ) : flag (x ∈ E i) = if x ∈ E i then (1 : ℝ) else 0 := by
      by_cases h : x ∈ E i <;> simp [h]
    simp only [he, Finset.sum_boole]
    exact Nat.cast_le.mpr ((Finset.card_le_card
      (show X.filter (fun x => x ∈ E i) ⊆ E i from fun _ hm => (Finset.mem_filter.mp hm).2)).trans
        (hE i))
  · have hread (t : ι) : ∑ x ∈ X, flag (F.hit i t x) ≤ H := by
      rw [← sum_setRow_mul X (fun x => flag (F.hit i t x))]
      exact hcap i t
    refine (Finset.sum_le_sum (fun t _ => hread t)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hI i)) hH

/-- B7.3.1. Delete high probability roots once for this whole family of
discarded terminal cells. -/
theorem trim_faults (d : FiniteLaw Ω) (hE : ∀ i, (E i).card ≤ D)
    (hI : ∀ i, (I i).card ≤ J)
    (hH : 0 ≤ H) (hcap : ∀ i t, F.read i t (setRow X) ≤ H) (δ : ℝ) :
    ∃ Y : Finset σ, Y ⊆ X ∧ (X \ Y).card * δ ≤ D + J * H ∧
      ∀ x ∈ Y, d.prob (fun i => F.fault E I i x) ≤ δ := by
  classical
  let Y := X.filter (fun x => d.prob (fun i => F.fault E I i x) ≤ δ)
  refine ⟨Y, Finset.filter_subset _ _, ?_, fun _ h => (Finset.mem_filter.mp h).2⟩
  calc
    _ = ∑ _x ∈ X \ Y, δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ X \ Y, d.prob (fun i => F.fault E I i x) := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hx₀, hn⟩ := Finset.mem_sdiff.mp hx
      exact le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hx₀, h.le⟩)
    _ ≤ ∑ x ∈ X, d.prob (fun i => F.fault E I i x) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => d.prob_nonneg _)
    _ ≤ _ := by
      unfold FiniteLaw.prob
      rw [← d.mean_sum]
      exact d.mean_le (F.sum_fault_one hE hI hH hcap)

end Cerny.Cells
