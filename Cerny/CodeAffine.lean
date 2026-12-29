module

public import Cerny.CodeUpdate

/-!
# Case B, §7.1. The diffuse affine map

At each root, its signed error is the weighted deviation of the full
terminal check from one. A physical cap on each cell makes the sum of
absolute errors small without independence between roots.
-/

@[expose] public section
noncomputable section

namespace Cerny.Checks

variable {σ ι Ω : Type*} [Fintype σ] [Fintype ι] [Fintype Ω] [DecidableEq σ]
    {F : Cells Ω σ ι} {d : FiniteLaw Ω}
    {X Y : Finset σ} {γ H M : ℝ} {w : Ω → σ → ℝ}
    (h : Checks F d X Y γ w) {b : σ → ℝ}

include h

omit [Fintype σ] in
theorem mean_weight (x : σ) : (d.mean fun i => w i x) = setRow Y x := by
  by_cases hx : x ∈ Y
  · rw [h.mass x hx, setRow, ite_eq_left hx]
  · simp only [fun i => h.outside i x hx, d.mean_const, setRow, ite_eq_right hx]

omit h in
theorem update_apply (hb : rowSupport b ⊆ X) (x : σ) :
    Code.act (F.update d w X) b x = b x -
      (d.mean fun i => w i x * ∑ y, b y * F.joint i x y) := by
  simp only [Code.act_apply, Cells.update, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single x]
    · rw [flag_of_true rfl, mul_one]
      by_cases hx : x ∈ X
      · rw [setRow, ite_eq_left hx, mul_one]
      · simp [support_subset_iff.mp hb x hx]
    · intro y _ hy
      rw [flag_of_false (Ne.symm hy), mul_zero, mul_zero]
    · simp
  · simp only [Cells.tested, ← d.mul_mean, ← d.mean_sum]
    apply congrArg d.mean
    funext i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∈ X
    · rw [setRow, ite_eq_left hy]; ring
    · simp [support_subset_iff.mp hb y hy]

theorem affine_error (hb : rowSupport b ⊆ X) (x : σ) :
    (setRow Y + Code.act (F.update d w X) b - b) x =
      d.mean fun i => w i x * (1 - ∑ y, b y * F.joint i x y) := by
  simp only [Pi.sub_apply, Pi.add_apply, update_apply hb, mul_sub, mul_one, d.mean_sub,
    h.mean_weight]
  ring

theorem affine_error_at_draw (i : Ω) (x : σ) (b : σ → ℝ) :
    |w i x * (1 - ∑ y, b y * F.joint i x y)| ≤
      ∑ t, 2 * |F.discrepancy i b t| * (setRow X x * flag (F.hit i t x)) := by
  have hn (t : ι) := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (abs_nonneg (F.discrepancy i b t)))
    (mul_nonneg ((setRow_unit X).nonneg x) (flag_nonneg (F.hit i t x)))
  by_cases hw : w i x = 0
  · rw [hw, zero_mul, abs_zero]
    exact Finset.sum_nonneg fun t _ => hn t
  obtain ⟨t, ht⟩ := F.exists_hit (h.retained i x hw)
  have hx : x ∈ X := h.sub (Classical.byContradiction fun hn => hw (h.outside i x hn))
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ t))
  rw [setRow, ite_eq_left hx, flag_of_true ht, one_mul, mul_one, abs_mul,
    abs_of_nonneg (h.nonneg i x), abs_sub_comm]
  simp only [fun y => F.joint_eq_of_hit ht y]
  exact mul_le_mul_of_nonneg_right (h.le_two i x) (abs_nonneg _)

/-- B7.1.3. The approximate fixed point estimate. -/
theorem affine_mass (hb : rowSupport b ⊆ X) (hH : 0 ≤ H)
    (hcell : ∀ i t, F.read i t (setRow X) ≤ H)
    (herr : ∀ i, massAbs (F.discrepancy i b) ≤ M) :
    massAbs (setRow Y + Code.act (F.update d w X) b - b) ≤ 2 * H * M := by
  unfold massAbs
  simp only [h.affine_error hb]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => d.abs_mean_le _)).trans ?_
  rw [← d.mean_sum]
  apply d.mean_le
  intro i
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => h.affine_error_at_draw i x b)).trans ?_
  rw [Finset.sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (herr i)
    (mul_nonneg (by norm_num) hH))
  rw [massAbs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [← Finset.mul_sum, mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hcell i t) (by norm_num)) (abs_nonneg _)

end Cerny.Checks
