module

public import Cerny.CodeCells

/-!
# Case B, §8.2. Bounds for a normalized terminal kernel

The expected upper bound charges one exceptional event per fixed row input.
For the quadratic lower bound we use t² ≥ 2kt − k² at the integer chart ratio.
-/

@[expose] public section
noncomputable section

namespace Cerny.Cells

variable {σ Ω ι : Type*} [Fintype σ] [Fintype Ω] [Fintype ι]
    {F : Cells Ω σ ι} {d : FiniteLaw Ω} {χ δ k H ε : ℝ} {b : σ → ℝ}

/-- Upper bounds for reading b in one terminal cell. -/
structure ReadCap (F : Cells Ω σ ι) (d : FiniteLaw Ω) (b : σ → ℝ)
    (k H ε : ℝ) : Prop where
  always : ∀ i t, F.read i t b ≤ H
  rare : d.prob (fun i => ∃ t, k < F.read i t b) ≤ ε

omit [Fintype Ω] in
theorem joint_row_bound {i : Ω} (hi : ∀ t, F.read i t b ≤ k) (x : σ) :
    (∑ y, b y * F.joint i x y) ≤ k * F.retained i x := by
  rw [joint_pairing, retained, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [mul_comm k]
  exact mul_le_mul_of_nonneg_left (hi t) (flag_nonneg _)

/-- B8.2.17. The absolute cap alone controls a kernel row even when a
rare-event bound for the given input is unavailable. -/
theorem kernel_row_always (hχ : 0 < χ) (hH : 0 ≤ H)
    (hf : ∀ i t, F.read i t b ≤ H) (x : σ) :
    ∑ y, b y * F.kernel d χ x y ≤ H / χ := by
  rw [kernel_pairing]
  exact div_le_div_of_nonneg_right (d.mean_le fun i =>
    (joint_row_bound (hf i) x).trans (mul_le_of_le_one_right hH (F.single i x))) hχ.le

/-- B8.2.18. A probabilistic cap improves the upper bound to the expected
chart ratio with an explicit error. -/
theorem ReadCap.kernel_row (h : F.ReadCap d b k H ε) (hr : F.Retention d χ δ)
    (hk : 0 ≤ k) (hH : 0 ≤ H) (x : σ) :
    ∑ y, b y * F.kernel d χ x y ≤ (k * (χ + δ) + H * ε) / χ := by
  rw [kernel_pairing]
  apply div_le_div_of_nonneg_right _ hr.pos.le
  let bad := fun i => ∃ t, k < F.read i t b
  have hi (i : Ω) : ∑ y, b y * F.joint i x y ≤
      k * F.retained i x + H * flag (bad i) := by
    by_cases hb : bad i
    · rw [flag_of_true hb, mul_one]
      exact (joint_row_bound (h.always i) x).trans
        ((mul_le_of_le_one_right hH (F.single i x)).trans
          (le_add_of_nonneg_left (mul_nonneg hk (F.retained_nonneg i x))))
    · rw [flag_of_false hb, mul_zero, add_zero]
      exact joint_row_bound (fun t => le_of_not_gt (fun ht => hb ⟨t, ht⟩)) x
  refine (d.mean_mono hi).trans ?_
  rw [d.mean_add, d.mul_mean, d.mul_mean]
  exact add_le_add (mul_le_mul_of_nonneg_left (hr.hi x) hk)
    (mul_le_mul_of_nonneg_left h.rare hH)

/-- B8.2.19. The mean total reading is bounded below by the retention
probability times the input mass. -/
theorem mean_total_read_ge (hr : F.Retention d χ δ) (hb : ∀ x, 0 ≤ b x) :
    (∑ x, b x) * (χ - δ) ≤ d.mean fun i => ∑ t, F.read i t b := by
  simp only [sum_read, d.mean_sum, d.mul_mean, Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hr.lo x) (hb x)

/-- B8.2.20. The tangent bound keeps the cardinality error explicit. -/
theorem kernel_lower (hr : F.Retention d χ δ) (hb : ∀ x, 0 ≤ b x) (hk : 0 ≤ k) :
    (2 * k * ((∑ x, b x) * (χ - δ)) - Fintype.card ι * k^2) / χ ≤
      ∑ x, b x * ∑ y, b y * F.kernel d χ x y := by
  rw [kernel_quadratic]
  apply div_le_div_of_nonneg_right _ hr.pos.le
  have hi (i : Ω) :
      2 * k * (∑ t, F.read i t b) - Fintype.card ι * k^2 ≤
      ∑ t, (F.read i t b)^2 := by
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun t (_ : t ∈ Finset.univ) =>
        show 2 * k * F.read i t b - k^2 ≤ (F.read i t b)^2 from
          by linarith [sq_nonneg (F.read i t b - k)])
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ] using hs
  refine le_trans ?_ (d.mean_mono hi)
  rw [d.mean_sub, d.mean_const, d.mul_mean]
  exact sub_le_sub_right
    (mul_le_mul_of_nonneg_left (mean_total_read_ge hr hb) (mul_nonneg (by norm_num) hk)) _

/-- B8.2.21. The terminal row deficit has a single scalar upper bound. -/
theorem ReadCap.kernel_deficit (h : F.ReadCap d b k H ε)
    (hr : F.Retention d χ δ) (hb : ∀ x, 0 ≤ b x) (hk : 0 ≤ k) (hH : 0 ≤ H)
    {κ : ℝ} (hκ : (k * (χ + δ) + H * ε) / χ ≤ κ) :
    ∑ x, b x * |κ - ∑ y, b y * F.kernel d χ x y| ≤
      (∑ x, b x) * κ -
        (2 * k * ((∑ x, b x) * (χ - δ)) - Fintype.card ι * k^2) / χ := by
  have hx (x : σ) := sub_nonneg.mpr ((h.kernel_row hr hk hH x).trans hκ)
  conv =>
    lhs
    simp only [fun x => abs_of_nonneg (hx x), mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
  exact sub_le_sub_left (kernel_lower hr hb hk) _

end Cerny.Cells
