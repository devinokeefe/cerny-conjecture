module

public import Cerny.ChartReturn
public import Cerny.RecordsCounts

/-!
# Case B, Part 6.3. An integer multiplicity with power-scale error

At least one output of the second image has deviation from the uniform
target at most the mean absolute deviation on that image. Its number
of antecedents in the first image gives the desired natural number.
-/

@[expose] public section

noncomputable section

namespace Cerny

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    {A : DFA α σ} {d : FiniteLaw Ω} {V : Ω → List α}
    {a w : List α} {ε D E : ℝ}

theorem uniform_integer_count {X R : Finset σ} (hX : X.Nonempty) (hR : R.Nonempty)
    (A : DFA α σ) (w : List α)
    (h : ((FiniteLaw.uniformOn X hX).transport (fun x => A.evalFrom x w)).lone
      (FiniteLaw.uniformOn R hR) ≤ ε) :
    ∃ k : ℕ, |(k : ℝ) * R.card - X.card| ≤ X.card * ε := by
  let p := (FiniteLaw.uniformOn X hX).transport (fun x => A.evalFrom x w)
  let q := FiniteLaw.uniformOn R hR
  let f (y : σ) := |p.wt y - q.wt y|
  obtain ⟨y, hy, hm⟩ := R.exists_min_image f hR
  have hsum := (Finset.sum_le_sum hm).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
      (fun i _ _ => show 0 ≤ f i from abs_nonneg _)).trans h)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  let k := (A.hits X w {y}).card
  have he : p.wt y = (X.card : ℝ)⁻¹ * k := by
    unfold p k
    rw [FiniteLaw.wt_transport, FiniteLaw.mean_uniformOn, ← A.sum_flag_hits]
    simp only [Finset.mem_singleton]
  have he' : q.wt y = (R.card : ℝ)⁻¹ := by simp [q, FiniteLaw.uniformOn, hy]
  have hx : 0 < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hr : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  have hid : (X.card : ℝ) * (R.card * f y) = |(k : ℝ) * R.card - X.card| := by
    unfold f
    rw [he, he', ← mul_assoc, ← abs_of_nonneg (mul_nonneg hx.le hr.le), ← abs_mul]
    congr 1
    field_simp
  exact ⟨k, hid.symm.trans_le (mul_le_mul_of_nonneg_left hsum hx.le)⟩

/-- The multiplicity is chosen from the two physical images. -/
theorem Mixer.integer_count (h : Mixer A d V ε)
    (hX : ∀ i, (A.rank a : ℝ) - A.rank (a ++ (V i ++ a)) ≤ D)
    (hR : ∀ i, (A.rank w : ℝ) - A.rank (w ++ (V i ++ a ++ w)) ≤ E) :
    ∃ k : ℕ, |(k : ℝ) * A.rank w - A.rank a| ≤
      A.rank a * (ε + 2 * D / A.rank a + 2 * E / A.rank w) :=
  uniform_integer_count _ _ A w (h.return_to_return hX hR)

end Cerny
