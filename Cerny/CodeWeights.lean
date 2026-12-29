module

public import Cerny.CodeFault

/-!
# Case B, §7.1. Forming conditional cell checks

A bounded normalization is enough both before and after removal of the
small exceptional family of terminal cells.
-/

@[expose] public section
noncomputable section

namespace Cerny.Cells

variable {σ ι Ω : Type*} [Fintype ι] [Fintype Ω]
    {F : Cells Ω σ ι} {d : FiniteLaw Ω} {χ δ θ γ : ℝ}
    {X Y : Finset σ} {E : Ω → Finset σ} {I : Ω → Finset ι}

/-- Sparsity is only needed for distinct labels on X. -/
def SparseAt (F : Cells Ω σ ι) (d : FiniteLaw Ω) (X : Finset σ)
    (E : Ω → Finset σ) (γ : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (d.mean fun i => flag (x ∉ E i) * F.joint i x y) ≤ γ

/-- A useful draw retains the marked input without any of the stated faults. -/
def usable (F : Cells Ω σ ι) (E : Ω → Finset σ) (I : Ω → Finset ι)
    (x : σ) (i : Ω) : Prop :=
  F.retained i x = 1 ∧ ¬F.fault E I i x

omit [Fintype Ω] in
theorem retained_le_flags (F : Cells Ω σ ι) (E : Ω → Finset σ) (I : Ω → Finset ι)
    (x : σ) (i : Ω) :
    F.retained i x ≤ flag (F.usable E I x i) + flag (F.fault E I i x) := by
  by_cases he : F.fault E I i x
  · rw [flag_of_true he]
    exact (F.single i x).trans (le_add_of_nonneg_left (flag_nonneg _))
  rw [flag_of_false he, add_zero]
  by_cases ht : ∃ t, F.hit i t x
  · obtain ⟨t, ht⟩ := ht
    have hr := F.retained_of_hit ht
    rw [hr, flag_of_true (show F.usable E I x i from ⟨hr, he⟩)]
  · have hr : F.retained i x = 0 := Finset.sum_eq_zero fun t _ =>
      flag_of_false (fun ht' => ht ⟨t, ht'⟩)
    rw [hr]
    exact flag_nonneg _

theorem usable_probability (hr : F.Retention d χ δ)
    (hθ : 1 / 2 + θ ≤ χ - δ)
    {x : σ} (hx : d.prob (fun i => F.fault E I i x) ≤ θ) :
    1 / 2 ≤ d.prob (F.usable E I x) := by
  have h := ((hθ.trans (hr.lo x)).trans (d.mean_mono (F.retained_le_flags E I x)))
  rw [d.mean_add] at h
  unfold FiniteLaw.prob at *
  linarith

/-- B7.1.4. One law of reweighted draws on all surviving roots. -/
theorem conditional_weights (hr : F.Retention d χ δ) (hθ : 1 / 2 + θ ≤ χ - δ)
    (hγ : 0 ≤ γ) (hs : F.SparseAt d X E γ) (hY : Y ⊆ X)
    (hprob : ∀ x ∈ Y, d.prob (fun i => F.fault E I i x) ≤ θ) :
    ∃ w : Ω → σ → ℝ, Checks F d X Y (2 * γ) w ∧
      ∀ i x, w i x ≠ 0 → F.usable E I x i := by
  classical
  let u := F.usable E I
  let w := fun i x => if x ∈ Y then flag (u x i) / d.prob (u x) else 0
  have hw₀ (i : Ω) (x : σ) : 0 ≤ w i x := by
    unfold w
    split
    · exact div_nonneg (flag_nonneg _) (d.prob_nonneg _)
    · exact le_rfl
  have hp (x : σ) (hx : x ∈ Y) : 1 / 2 ≤ d.prob (u x) :=
    usable_probability hr hθ (hprob x hx)
  have hw₂ (i : Ω) (x : σ) : w i x ≤ 2 := by
    unfold w
    split
    · rename_i hx
      have h := hp x hx
      rw [div_le_iff₀ (by linarith : 0 < d.prob (u x))]
      linarith [flag_le_one (u x i)]
    · norm_num
  have hout (i : Ω) (x : σ) (hx : x ∉ Y) : w i x = 0 := by simp [w, hx]
  have hu (i : Ω) (x : σ) (hi : w i x ≠ 0) : F.usable E I x i := by
    by_contra hn
    have hf : flag (u x i) = 0 := flag_of_false hn
    exact hi (by simp [w, hf])
  refine ⟨w, ⟨hY, hw₀, hw₂, hout, ?_, fun i x hi => (hu i x hi).1, ?_⟩, hu⟩
  · intro x hx
    have h := hp x hx
    have hpos : 0 < d.prob (u x) := by linarith
    simp only [w, ite_eq_left hx, div_eq_mul_inv, d.mean_mul]
    exact mul_inv_cancel₀ hpos.ne'
  · intro x y hy hxy
    by_cases hx : x ∈ Y
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs x (hY hx) y hy hxy)
        (by norm_num : (0 : ℝ) ≤ 2))
      rw [← d.mul_mean]
      apply d.mean_mono
      intro i
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (F.joint_nonneg i x y)
      by_cases he : w i x = 0
      · rw [he]
        exact mul_nonneg (by norm_num) (flag_nonneg _)
      · have hn : x ∉ E i := fun h => (hu i x he).2 (.inl h)
        rw [flag_of_true hn, mul_one]
        exact hw₂ i x
    · simp only [fun i => hout i x hx, zero_mul, d.mean_const]
      exact mul_nonneg (by norm_num) hγ

end Cerny.Cells
