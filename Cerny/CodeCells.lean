module

public import Cerny.CorrectionCarrier

/-!
# Case B, §§7 and 8.2. Reading retained terminal cells

The cell index type is the type of retained cells. Membership depends on
the sampled terminal word. An input may hit no retained cell.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- Retained-cell incidences. At most one retained cell contains an output. -/
structure Cells (Ω σ ι : Type*) [Fintype ι] where
  hit : Ω → ι → σ → Prop
  single : ∀ i x, ∑ t, flag (hit i t x) ≤ 1

namespace Cells

variable (F : Cells Ω σ ι)

/-- Number of retained cells hit by x on draw i. -/
def retained (i : Ω) (x : σ) : ℝ := ∑ t, flag (F.hit i t x)

/-- In one realization, the number of common retained cells. -/
def joint (i : Ω) (x y : σ) : ℝ := ∑ t, flag (F.hit i t x) * flag (F.hit i t y)

/-- Normalized mean of the co-membership matrices. -/
def kernel (d : FiniteLaw Ω) (χ : ℝ) (x y : σ) : ℝ :=
  (d.mean fun i => F.joint i x y) / χ

omit [Fintype Ω] in
theorem retained_nonneg (i : Ω) (x : σ) : 0 ≤ F.retained i x :=
  Finset.sum_nonneg (fun _ _ => flag_nonneg _)

omit [Fintype Ω] in
theorem joint_nonneg (i : Ω) (x y : σ) : 0 ≤ F.joint i x y :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (flag_nonneg _) (flag_nonneg _))

omit [Fintype Ω] in
theorem joint_diag (i : Ω) (x : σ) : F.joint i x x = F.retained i x := by
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : F.hit i t x <;> simp [h]

omit [Fintype Ω] in
theorem joint_symm (i : Ω) (x y : σ) : F.joint i x y = F.joint i y x :=
  Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

variable {d : FiniteLaw Ω} {χ δ : ℝ}

/-- Uniform single-input bounds on the probability of retention. -/
structure Retention (d : FiniteLaw Ω) (χ δ : ℝ) : Prop where
  pos : 0 < χ
  lo : ∀ x, χ - δ ≤ d.mean fun i => F.retained i x
  hi : ∀ x, (d.mean fun i => F.retained i x) ≤ χ + δ

theorem kernel_symm (d : FiniteLaw Ω) (χ : ℝ) (x y : σ) :
    F.kernel d χ x y = F.kernel d χ y x := by
  simp only [kernel, fun i => F.joint_symm i x y]

theorem kernel_nonneg (d : FiniteLaw Ω) (hχ : 0 ≤ χ) (x y : σ) :
    0 ≤ F.kernel d χ x y :=
  div_nonneg (d.mean_nonneg (fun i => F.joint_nonneg i x y)) hχ

theorem kernel_diag (d : FiniteLaw Ω) (χ : ℝ) (x : σ) :
    F.kernel d χ x x = (d.mean fun i => F.retained i x) / χ := by
  simp only [kernel, joint_diag]

theorem kernel_diag_half (h : F.Retention d χ δ) (hδ : 2 * δ ≤ χ) (x : σ) :
    1 ≤ 2 * F.kernel d χ x x := by
  rw [kernel_diag, ← mul_div_assoc, le_div_iff₀ h.pos]
  linarith [h.lo x]

variable [Fintype σ]

/-- Reading one real row on a retained cell. -/
def read (i : Ω) (t : ι) (b : σ → ℝ) : ℝ := ∑ x, b x * flag (F.hit i t x)

omit [Fintype Ω] in
theorem read_nonneg (i : Ω) (t : ι) {b : σ → ℝ} (hb : ∀ x, 0 ≤ b x) :
    0 ≤ F.read i t b :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (hb x) (flag_nonneg _))

omit [Fintype Ω] in
theorem sum_read (i : Ω) (b : σ → ℝ) :
    (∑ t, F.read i t b) = ∑ x, b x * F.retained i x := by
  simp only [read, retained, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Fintype Ω] in
theorem joint_pairing (i : Ω) (x : σ) (b : σ → ℝ) :
    (∑ y, b y * F.joint i x y) = ∑ t, flag (F.hit i t x) * F.read i t b := by
  simp only [joint, read, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro y _
  ring

omit [Fintype Ω] in
/-- B8.2.15. The quadratic form of the joint kernel equals the sum of
squared readings on the cells. -/
theorem joint_quadratic (i : Ω) (b : σ → ℝ) :
    (∑ x, b x * ∑ y, b y * F.joint i x y) = ∑ t, (F.read i t b)^2 := by
  simp_rw [joint_pairing]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [sq]
  conv => rhs; lhs; unfold read
  simp only [Finset.sum_mul, mul_assoc]

/-- B8.2.16. Kernel rows are expected readings after normalization. -/
theorem kernel_pairing (d : FiniteLaw Ω) (χ : ℝ) (x : σ) (b : σ → ℝ) :
    (∑ y, b y * F.kernel d χ x y) =
      (d.mean fun i => ∑ y, b y * F.joint i x y) / χ := by
  simp only [kernel, d.mean_sum, d.mul_mean, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]

theorem kernel_quadratic (d : FiniteLaw Ω) (χ : ℝ) (b : σ → ℝ) :
    (∑ x, b x * ∑ y, b y * F.kernel d χ x y) =
      (d.mean fun i => ∑ t, (F.read i t b)^2) / χ := by
  rw [show (fun i => ∑ t, (F.read i t b)^2) =
      (fun i => ∑ x, b x * ∑ y, b y * F.joint i x y) from
    funext (fun i => (F.joint_quadratic i b).symm)]
  simp only [kernel_pairing, d.mean_sum, d.mul_mean, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]

omit [Fintype Ω] in
theorem read_sub (i : Ω) (t : ι) (a b : σ → ℝ) :
    F.read i t (a - b) = F.read i t a - F.read i t b := by
  simp only [read, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [Fintype Ω] in
theorem sum_abs_read_le (i : Ω) (b : σ → ℝ) :
    (∑ t, |F.read i t b|) ≤ massAbs b := by
  calc
    _ ≤ ∑ t, F.read i t (fun x => |b x|) := by
      apply Finset.sum_le_sum
      intro t _
      unfold read
      apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
      exact Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (flag_nonneg _)]
    _ ≤ _ := by
      rw [sum_read]
      exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (abs_nonneg _) (F.single i x)

end Cells

end Cerny
