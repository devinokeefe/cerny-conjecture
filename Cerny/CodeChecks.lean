module

public import Cerny.CodeLeverage

/-!
# Case B, §7.1. Weights of terminal checks

The observable at a root x is the entire cell containing x. Discarding
draws is permitted separately at each root before normalizing the weights.
The matrix is defined on the whole state space and has zero output outside X.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ ι Ω : Type*} [Fintype σ] [Fintype ι] [Fintype Ω]

/-- Reweighted terminal checks. Every usable root has total weight one.
A permitted draw has density at most two, and companions are diffuse. -/
structure Checks (F : Cells Ω σ ι) (d : FiniteLaw Ω) (X Y : Finset σ)
    (γ : ℝ) (w : Ω → σ → ℝ) : Prop where
  sub : Y ⊆ X
  nonneg : ∀ i x, 0 ≤ w i x
  le_two : ∀ i x, w i x ≤ 2
  outside : ∀ i x, x ∉ Y → w i x = 0
  mass : ∀ x ∈ Y, (d.mean fun i => w i x) = 1
  retained : ∀ i x, w i x ≠ 0 → F.retained i x = 1
  sparse : ∀ x y, y ∈ X → x ≠ y → (d.mean fun i => w i x * F.joint i x y) ≤ γ

namespace Cells

variable (F : Cells Ω σ ι) (d : FiniteLaw Ω)
    (w : Ω → σ → ℝ)

omit [Fintype σ] [Fintype Ω] in
theorem joint_le_one (i : Ω) (x y : σ) : F.joint i x y ≤ 1 := by
  refine le_trans ?_ (F.single i x)
  exact Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (flag_nonneg _) (flag_le_one _)

omit [Fintype σ] [Fintype Ω] in
theorem retained_of_hit {i : Ω} {x : σ} {t : ι} (h : F.hit i t x) :
    F.retained i x = 1 := by
  refine le_antisymm (F.single i x) ?_
  have hle := Finset.single_le_sum (f := fun a => flag (F.hit i a x))
    (fun _ _ => flag_nonneg _) (Finset.mem_univ t)
  rwa [flag_of_true h] at hle

omit [Fintype σ] [Fintype Ω] in
theorem exists_hit {i : Ω} {x : σ} (h : F.retained i x = 1) :
    ∃ t, F.hit i t x := by
  by_contra hn
  have he : F.retained i x = 0 := Finset.sum_eq_zero fun t _ =>
    flag_of_false (fun ht => hn ⟨t, ht⟩)
  exact zero_ne_one (he.symm.trans h)

omit [Fintype σ] [Fintype Ω] in
theorem joint_eq_of_hit {i : Ω} {x : σ} {t : ι} (h : F.hit i t x) (y : σ) :
    F.joint i x y = flag (F.hit i t y) := by
  classical
  have hzero : (∑ a ∈ Finset.univ.erase t, flag (F.hit i a x)) = 0 := by
    have he := Finset.add_sum_erase Finset.univ
      (fun a => flag (F.hit i a x)) (Finset.mem_univ t)
    rw [flag_of_true h, show ∑ a, flag (F.hit i a x) = 1 from F.retained_of_hit h] at he
    linarith
  unfold joint
  rw [Finset.sum_eq_single t]
  · rw [flag_of_true h, one_mul]
  · intro u hu hut
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (f := fun a => flag (F.hit i a x)) (fun _ _ => flag_nonneg _)).mp hzero u
        (Finset.mem_erase.mpr ⟨hut, hu⟩)
    rw [he, zero_mul]
  · simp

/-- Pair incidence averaged with the specified root weights. -/
def tested (x y : σ) : ℝ := d.mean fun i => w i x * F.joint i x y

variable [DecidableEq σ]

/-- The diagonal update is the identity on X except for the subtraction
of the mean check. Summands are indexed by input first, output second. -/
def update (X : Finset σ) (y x : σ) : ℝ :=
  setRow X x * flag (x = y) - setRow X y * F.tested d w x y

end Cells

namespace Checks

variable {F : Cells Ω σ ι} {d : FiniteLaw Ω}
    {X Y : Finset σ} {γ H : ℝ} {w : Ω → σ → ℝ}
    (h : Checks F d X Y γ w)

include h in
omit [Fintype σ] in
theorem tested_nonneg (x y : σ) : 0 ≤ F.tested d w x y :=
  d.mean_nonneg fun i => mul_nonneg (h.nonneg i x) (F.joint_nonneg i x y)

include h in
omit [Fintype σ] in
theorem tested_outside (x : σ) (hx : x ∉ Y) (y : σ) : F.tested d w x y = 0 := by
  simp only [Cells.tested, fun i => h.outside i x hx, zero_mul, d.mean_const]

include h in
omit [Fintype σ] in
theorem tested_diag (x : σ) (hx : x ∈ Y) : F.tested d w x x = 1 := by
  have he (i : Ω) : w i x * F.joint i x x = w i x := by
    by_cases hz : w i x = 0
    · simp [hz]
    · rw [F.joint_diag, h.retained i x hz, mul_one]
  simpa only [Cells.tested, he] using h.mass x hx

variable [DecidableEq σ]

include h in
/-- B7.1.1. Column conditioning at the roots costs at most two in the
absolute row sums, even when the input label lies outside X. -/
theorem tested_row (hH : 0 ≤ H) (hcell : ∀ i t, F.read i t (setRow X) ≤ H) (y : σ) :
    ∑ x, F.tested d w x y ≤ 2 * H := by
  unfold Cells.tested
  rw [← d.mean_sum]
  apply d.mean_le
  intro i
  have hu : ∑ x, setRow X x * F.joint i y x ≤ H := by
    rw [F.joint_pairing]
    refine le_trans ?_ (mul_le_of_le_one_left hH (F.single i y))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (hcell i t) (flag_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [F.joint_symm i x y, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (F.joint_nonneg i y x)
  by_cases hx : x ∈ X
  · simpa [setRow, hx] using h.le_two i x
  · simp [setRow, hx, h.outside i x (fun hy => hx (h.sub hy))]

end Checks

end Cerny
