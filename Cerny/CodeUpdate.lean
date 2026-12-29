module

public import Cerny.CodeChecks

/-!
# Case B, §7.1. Size estimates for the diffuse check matrix

On active labels the diagonal vanishes exactly. Each omitted column is a
unit column or zero. The off-diagonal estimate is only needed on the
active columns.
-/

@[expose] public section
noncomputable section

namespace Cerny.Checks

variable {σ ι Ω : Type*} [Fintype σ] [Fintype ι] [Fintype Ω] [DecidableEq σ]
    {F : Cells Ω σ ι} {d : FiniteLaw Ω}
    {X Y : Finset σ} {γ H : ℝ} {w : Ω → σ → ℝ}
    (h : Checks F d X Y γ w)

include h

omit [Fintype σ] in
theorem update_diag (x : σ) : F.update d w X x x = flag (x ∈ X \ Y) := by
  by_cases hx : x ∈ Y
  · simp [Cells.update, h.tested_diag x hx, setRow, hx, h.sub hx]
  · by_cases hX : x ∈ X <;>
      simp [Cells.update, h.tested_outside x hx, setRow, hx, hX]

omit [Fintype σ] in
theorem update_off {x y : σ} (hxy : x ≠ y) :
    |F.update d w X y x| = setRow X y * F.tested d w x y := by
  rw [Cells.update, flag_of_false hxy, mul_zero, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg ((setRow_unit X).nonneg _) (h.tested_nonneg _ _))]

theorem update_mass (hH : 0 ≤ H) (hcell : ∀ i t, F.read i t (setRow X) ≤ H) (y : σ) :
    massAbs (F.update d w X y) ≤ 1 + 2 * H := by
  have he : ∑ x, flag (x = y) = 1 := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  refine le_trans ?_ (add_le_add he.le (h.tested_row hH hcell y))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hxy : x = y
  · subst x
    rw [h.update_diag, abs_of_nonneg (flag_nonneg _), flag_of_true rfl]
    exact (flag_le_one _).trans (le_add_of_nonneg_right (h.tested_nonneg _ _))
  · rw [h.update_off hxy, flag_of_false hxy, zero_add]
    exact mul_le_of_le_one_left (h.tested_nonneg _ _) ((setRow_unit X).le_one y)

omit [Fintype σ] in
theorem update_entry_sq (hγ : 0 ≤ γ) (x y : σ) :
    (F.update d w X y x)^2 ≤
      setRow (X \ Y) y * flag (x = y) + γ * F.tested d w x y := by
  by_cases hxy : x = y
  · subst x
    rw [h.update_diag, flag_of_true rfl, mul_one]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hγ (h.tested_nonneg _ _)))
    by_cases hh : y ∈ X \ Y <;> simp [setRow, hh]
  · rw [← sq_abs, h.update_off hxy, flag_of_false hxy, mul_zero, zero_add, sq]
    by_cases hy : y ∈ X
    · rw [setRow, ite_eq_left hy, one_mul]
      exact mul_le_mul_of_nonneg_right (h.sparse x y hy hxy) (h.tested_nonneg x y)
    · rw [setRow, ite_eq_right hy, zero_mul, zero_mul]
      exact mul_nonneg hγ (h.tested_nonneg x y)

/-- B7.1.2. Frobenius estimate. The only charge for a missing chart
coordinate is a single unit on its diagonal. -/
theorem update_energy (hγ : 0 ≤ γ) (hH : 0 ≤ H)
    (hcell : ∀ i t, F.read i t (setRow X) ≤ H) :
    Code.energy (F.update d w X) ≤
      (X \ Y).card + Fintype.card σ * (γ * (2 * H)) := by
  have hrow (y : σ) :
      score (F.update d w X y) ≤ setRow (X \ Y) y + γ * (2 * H) := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      h.update_entry_sq hγ x y).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hd : (∑ x, flag (x = y)) = 1 := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro x _ hx
        simp [hx]
      · simp
    rw [hd, mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.tested_row hH hcell y) hγ)
  refine (Finset.sum_le_sum (s := Finset.univ) fun y _ => hrow y).trans_eq ?_
  rw [Finset.sum_add_distrib, sum_setRow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end Cerny.Checks
