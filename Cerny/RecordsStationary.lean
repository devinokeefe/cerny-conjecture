module

public import Cerny.FiniteLaw
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Part 1.4. Stationary laws for finite kernels

A row-stochastic matrix fixes the column of ones, so it also has a nonzero
signed fixed row. The absolute values of its entries form a subinvariant
row with unchanged total mass. Equality in each coordinate and normalization
give a stationary probability law.
-/

@[expose] public section

namespace Cerny.FiniteLaw

open scoped Matrix
open Matrix

theorem exists_stationary {σ : Type*} [Fintype σ] [Nonempty σ]
    (P : σ → FiniteLaw σ) :
    ∃ d : FiniteLaw σ, ∀ y : σ, d.mean (fun x => (P x).wt y) = d.wt y := by
  classical
  let M : Matrix σ σ ℝ := Matrix.of fun x y => (P x).wt y
  have hright : (M - 1) *ᵥ (1 : σ → ℝ) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    ext x
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact (P x).sum_eq_one
  have hdet := Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, one_ne_zero, hright⟩
  obtain ⟨v, hv, hl⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at hl
  have hrow (y : σ) : ∑ x, v x * (P x).wt y = v y := congrFun hl y
  have hle (y : σ) : |v y| ≤ ∑ x, |v x| * (P x).wt y := by
    calc
      _ = |∑ x, v x * (P x).wt y| := congrArg abs (hrow y).symm
      _ ≤ _ := (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun x _ => by rw [abs_mul, abs_of_nonneg ((P x).nonneg _)]
  have hsum : ∑ y, |v y| = ∑ y, ∑ x, |v x| * (P x).wt y := by
    rw [Finset.sum_comm (f := fun y x => |v x| * (P x).wt y)]
    simp only [← Finset.mul_sum, sum_eq_one, mul_one]
  have he (y : σ) : ∑ x, |v x| * (P x).wt y = |v y| := by
    apply le_antisymm _ (hle y)
    by_contra! hlt
    exact hsum.not_lt (Finset.sum_lt_sum (fun i _ => hle i) ⟨y, Finset.mem_univ _, hlt⟩)
  let s := ∑ x, |v x|
  have hs : 0 < s := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨x, Finset.mem_univ _, abs_pos.mpr hx⟩
  let d : FiniteLaw σ := {
    wt := fun x => |v x| / s
    nonneg := fun _ => div_nonneg (abs_nonneg _) hs.le
    sum_eq_one := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ hs.ne' }
  refine ⟨d, fun y => ?_⟩
  change ∑ x, |v x| / s * (P x).wt y = |v y| / s
  simp_rw [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, he y]

end Cerny.FiniteLaw
