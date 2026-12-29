module

public import Cerny.CodeSparse
public import Cerny.ChartPhysical

/-!
# Case B, Part 6.4. Uniform retention

Use the retained count divided by the protected size for χ. This
makes the cell count identity exact. The mean absolute calibration
loss enters only through the retention tolerance.
-/

@[expose] public section
noncomputable section

namespace Cerny.Chart

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    {A : DFA α σ} {R Y : Finset σ} {W : Ω → List α}
    {d : FiniteLaw Ω} {ℓ : List α} {ε E χ δ : ℝ}

omit [DecidableEq σ] in
/-- B6.4.2. The expected count of retained labels is a probability
under the physical one-state law. -/
theorem retained_mass (A : DFA α σ) (d : FiniteLaw Ω) (W : Ω → List α)
    (ℓ : List α) (Y : Finset σ) (x : σ) :
    (d.mean fun i => (Cells.physical A W ℓ Y).retained i x) =
      ∑ y ∈ Y, (outputLaw A d (fun i => W i ++ ℓ) x).wt y := by
  simp only [Cells.retained, Cells.physical_hit, outputLaw, FiniteLaw.wt_transport]
  rw [d.mean_sum Finset.univ
    (fun t : ↥Y => fun i => flag (A.evalFrom x (W i ++ ℓ) = t.val))]
  exact Finset.sum_coe_sort Y (fun y => d.mean fun i => flag (A.evalFrom x (W i ++ ℓ) = y))

/-- B6.4.3. The scaled total error separates into single-input mixing
and a single ℓ¹ calibration term. -/
theorem retained_error (hR : R.Nonempty) (hY : Y ⊆ A.fullImage ℓ)
    (hm : Mixer A d W ε)
    (hc : (∑ y ∈ A.fullImage ℓ, |A.pushRow ℓ (meanCounts A R d W) y - 1|) ≤ E)
    (x : σ) :
    |R.card * (d.mean fun i => (Cells.physical A W ℓ Y).retained i x) -
      (Y.card : ℝ)| ≤ R.card * ε + E := by
  let V := fun i => W i ++ ℓ
  let p := outputLaw A d V x
  let q := A.wordLaw d V (FiniteLaw.uniformOn R hR)
  have h₁ : |(∑ y ∈ Y, p.wt y) - ∑ y ∈ Y, q.wt y| ≤ ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y)
      (fun _ _ _ => abs_nonneg _)).trans ((hm.suffix ℓ).input x (FiniteLaw.uniformOn R hR))
  have h₂ : |R.card * (∑ y ∈ Y, q.wt y) - (Y.card : ℝ)| ≤ E := by
    have he : (Y.card : ℝ) = ∑ _y ∈ Y, (1 : ℝ) := by simp
    rw [Finset.mul_sum, he, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [push_meanCounts] at hc
    simp only [meanCounts_eq A hR] at hc
    exact (Finset.sum_le_sum_of_subset_of_nonneg hY (fun _ _ _ => abs_nonneg _)).trans hc
  rw [retained_mass]
  refine (abs_sub_le _ (R.card * (∑ y ∈ Y, q.wt y)) _).trans (add_le_add ?_ h₂)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)

/-- B6.4.4. Uniform retention at the exact cell ratio. -/
theorem retention (hR : R.Nonempty) (hY : Y ⊆ A.fullImage ℓ)
    (hm : Mixer A d W ε)
    (hc : (∑ y ∈ A.fullImage ℓ, |A.pushRow ℓ (meanCounts A R d W) y - 1|) ≤ E)
    (hχ : 0 < χ) (he : (Y.card : ℝ) = R.card * χ)
    (hδ : R.card * ε + E ≤ R.card * δ) :
    (Cells.physical A W ℓ Y).Retention d χ δ := by
  have h (x : σ) := abs_le.mp ((retained_error hR hY hm hc x).trans hδ)
  have hr : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  refine ⟨hχ, fun x => ?_, fun x => ?_⟩
  · apply le_of_mul_le_mul_left _ hr
    linarith [(h x).1]
  · apply le_of_mul_le_mul_left _ hr
    linarith [(h x).2]

end Cerny.Chart
