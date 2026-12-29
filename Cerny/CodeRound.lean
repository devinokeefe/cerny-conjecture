module

public import Cerny.CodeClip

/-!
# Case B, §7.3. Integrality from one active root

On a given cell draw, replace the companions by the true integer entries
of the mask. Averaging their absolute change only uses the off-diagonal
sparsity estimate against a fixed error row.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ ι Ω : Type*} [Fintype σ] [Fintype ι] [Fintype Ω]
    {F : Cells Ω σ ι} {d : FiniteLaw Ω} {X Y : Finset σ}
    {w : Ω → σ → ℝ} {a b : σ → ℝ} {γ η : ℝ}

omit [Fintype Ω] in
theorem Cells.read_integral (F : Cells Ω σ ι) (hb : IntegralRow b)
    (i : Ω) (t : ι) : ∃ z : ℤ, F.read i t b = (z : ℝ) := by
  classical
  choose v hv using hb
  refine ⟨∑ x, if F.hit i t x then v x else 0, ?_⟩
  rw [Cells.read, Int.cast_sum]
  exact Finset.sum_congr rfl fun x _ => by
    by_cases hx : F.hit i t x <;> simp [hx, hv]

/-- Absolute change contributed by companions other than x. -/
def Cells.companions (F : Cells Ω σ ι) (i : Ω) (x : σ) (a b : σ → ℝ) : ℝ :=
  ∑ y, |a y - b y| * flag (x ≠ y) * F.joint i x y

omit [Fintype Ω] in
/-- B7.3.4. One exact integral candidate at a marked position. -/
theorem Cells.round_on_cell {i : Ω} {x : σ} {t : ι} (hx : F.hit i t x)
    (hb : IntegralRow b) (he : |F.read i t a - 1| ≤ η) :
    |a x - roundRow a x| ≤ η + F.companions i x a b := by
  obtain ⟨z, hz⟩ := F.read_integral hb i t
  obtain ⟨r, hr⟩ := hb x
  have hsum : ∑ y, (a y - b y) * flag (x ≠ y) * F.joint i x y =
      (F.read i t a - 1) - (a x - (b x + 1 - F.read i t b)) := by
    have heq : ∑ y, (a y - b y) * flag (x = y) = a x - b x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        rw [flag_of_false (Ne.symm hy), mul_zero]
      · simp
    have hd : (F.read i t a - 1) - (a x - (b x + 1 - F.read i t b)) =
        F.read i t (a - b) - (a x - b x) := by rw [F.read_sub]; ring
    rw [hd, ← heq, Cells.read, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [F.joint_eq_of_hit hx y]
    by_cases hy : x = y
    · subst y; simp [hx]
    · simp [hy]
  have hbound := Finset.abs_sum_le_sum_abs
      (fun y => (a y - b y) * flag (x ≠ y) * F.joint i x y) Finset.univ
  rw [hsum, abs_sub_comm] at hbound
  have hc : |a x - (b x + 1 - F.read i t b)| ≤ η + F.companions i x a b := by
    have hu : (∑ y, |(a y - b y) * flag (x ≠ y) * F.joint i x y|) =
        F.companions i x a b := by
      exact Finset.sum_congr rfl fun y _ => by
        rw [abs_mul, abs_mul, abs_of_nonneg (flag_nonneg _), abs_of_nonneg (F.joint_nonneg _ _ _)]
    rw [hu] at hbound
    have hh := abs_sub_le (a x - (b x + 1 - F.read i t b)) (F.read i t a - 1) 0
    rw [sub_zero, sub_zero] at hh
    linarith
  have heq : b x + 1 - F.read i t b = ((r + 1 - z : ℤ) : ℝ) := by simp [hr, hz]
  rw [heq] at hc
  exact (round_le (a x) (r + 1 - z)).trans hc

theorem Checks.companion_mean (h : Checks F d X Y γ w) (hγ : 0 ≤ γ)
    (ha : rowSupport a ⊆ X) (hb : rowSupport b ⊆ X) (x : σ) :
    (d.mean fun i => w i x * F.companions i x a b) ≤ γ * massAbs (a - b) := by
  simp only [Cells.companions, Finset.mul_sum, d.mean_sum, massAbs, Pi.sub_apply]
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : y ∈ X
  · by_cases hxy : x = y
    · simp only [hxy, flag_of_false (not_not.mpr (rfl : y = y)), mul_zero, zero_mul, d.mean_const]
      exact mul_nonneg hγ (abs_nonneg _)
    · simp only [flag_of_true hxy, mul_one]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.sparse x y hy hxy) (abs_nonneg _))
      rw [← d.mean_mul]
      exact d.mean_mono (fun i => le_of_eq (by ring))
  · simp [support_subset_iff.mp ha y hy, support_subset_iff.mp hb y hy]

/-- B7.3.5. After reweighting the accurate draws, each active coordinate
is close to its rounded value on every fixed eligible mask. -/
theorem Checks.round_bound (h : Checks F d X Y γ w) (hγ : 0 ≤ γ)
    (ha : rowSupport a ⊆ X) (hb : rowSupport b ⊆ X) (hint : IntegralRow b)
    {x : σ} (hx : x ∈ Y)
    (he : ∀ i, w i x ≠ 0 → ∀ t, F.hit i t x → |F.read i t a - 1| ≤ η) :
    |a x - roundRow a x| ≤ η + γ * massAbs (a - b) := by
  have hi (i : Ω) : w i x * |a x - roundRow a x| ≤
      w i x * η + w i x * F.companions i x a b := by
    by_cases hw : w i x = 0
    · simp [hw]
    obtain ⟨t, ht⟩ := F.exists_hit (h.retained i x hw)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (Cells.round_on_cell ht hint (he i hw t ht)) (h.nonneg i x)
  have hm := d.mean_mono hi
  rw [d.mean_mul, d.mean_add, d.mean_mul, h.mass x hx, one_mul, one_mul] at hm
  exact hm.trans (add_le_add le_rfl (h.companion_mean hγ ha hb x))

end Cerny
