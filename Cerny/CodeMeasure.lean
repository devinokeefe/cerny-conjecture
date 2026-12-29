module

public import Cerny.CodeWeights

/-!
# Case B, §7.4. Measuring a rounded row

The readout is a normalized expectation of the signed deviation from
one on the retained cell. Unretained outputs contribute zero.
-/

@[expose] public section
noncomputable section

namespace Cerny.Cells

variable {σ Ω ι : Type*} [Fintype σ] [Fintype Ω] [Fintype ι]
    {F : Cells Ω σ ι} {d : FiniteLaw Ω} {a b : σ → ℝ}
    {χ H θ δ : ℝ} {I : Ω → Finset ι} {E : Ω → Finset σ}

/-- B7.4.3. Signed measurement identity. -/
theorem measurement_eq (F : Cells Ω σ ι) (d : FiniteLaw Ω)
    (χ : ℝ) (x : σ) (b : σ → ℝ) :
    measurement (F.kernel d χ) x b =
      (d.mean fun i => ∑ t, flag (F.hit i t x) * F.discrepancy i b t) / χ := by
  rw [measurement, F.kernel_pairing, F.kernel_diag, ← sub_div, ← d.mean_sub]
  simp only [F.joint_pairing, discrepancy, Pi.sub_apply, readMap_apply,
    mul_sub, mul_one, Finset.sum_sub_distrib, retained]

omit [Fintype Ω] in
theorem deviation_bound {i : Ω} {x : σ} (h : 0 ≤ H)
    (he : ∀ t, F.hit i t x → |F.discrepancy i b t| ≤ H) :
    |∑ t, flag (F.hit i t x) * F.discrepancy i b t| ≤ H := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_of_le_one_left h (F.single i x))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t _
  rw [abs_mul, abs_of_nonneg (flag_nonneg _)]
  by_cases hx : F.hit i t x
  · exact mul_le_mul_of_nonneg_left (he t hx) (flag_nonneg _)
  · simp [hx]

/-- B7.4.4. Cells with exact readings contribute nothing to the measurement. -/
theorem measurement_of_exact (hχ : 0 < χ) (hH : 0 ≤ H)
    (hbound : ∀ i, massAbs (F.discrepancy i b) ≤ H)
    (he : ∀ i t, t ∉ I i → F.read i t b = 1)
    (x : σ) (hx : d.prob (fun i => F.fault E I i x) ≤ θ) :
    |measurement (F.kernel d χ) x b| ≤ θ * H / χ := by
  rw [measurement_eq, abs_div, abs_of_pos hχ]
  apply div_le_div_of_nonneg_right _ hχ.le
  refine (d.abs_mean_le _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hx hH))
  rw [FiniteLaw.prob, ← d.mean_mul]
  apply d.mean_mono
  intro i
  apply deviation_bound (mul_nonneg (flag_nonneg _) hH)
  intro t hit
  by_cases h : F.fault E I i x
  · rw [flag_of_true h, one_mul]
    exact (abs_le_massAbs _ t).trans (hbound _)
  · have ht : t ∉ I i := fun hm => h (.inr ⟨t, hm, hit⟩)
    simp [discrepancy, readMap_apply, he i t ht, h]

variable [DecidableEq σ] {X : Finset σ}

omit [Fintype Ω] in
theorem read_unit_le (hb : UnitRowOn b X)
    (F : Cells Ω σ ι) (i : Ω) (t : ι) :
    F.read i t b ≤ F.read i t (setRow X) := by
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_right _ (flag_nonneg _)
  by_cases hx : x ∈ X
  · rw [setRow, ite_eq_left hx]
    exact hb.le_one _
  · simp [hb.outside x hx, setRow, hx]

/-- B7.4.5. A uniform bound on any actual mask. -/
theorem measurement_unit_le (hb : UnitRowOn b X) (hχ : 0 < χ) (hH : 0 ≤ H)
    (hcap : ∀ i t, F.read i t (setRow X) ≤ H) (x : σ) :
    |measurement (F.kernel d χ) x b| ≤ (H + 1) / χ := by
  rw [measurement_eq, abs_div, abs_of_pos hχ]
  apply div_le_div_of_nonneg_right _ hχ.le
  refine (d.abs_mean_le _).trans (d.mean_le ?_)
  intro i
  apply deviation_bound (by linarith)
  intro t _
  change |F.read i t b - 1| ≤ H + 1
  rw [abs_le]
  exact ⟨by linarith [F.read_nonneg i t hb.nonneg],
    by linarith [(read_unit_le hb F i t).trans (hcap i t)]⟩

omit [DecidableEq σ] [Fintype σ] in
theorem kernel_off {x y : σ} {γ : ℝ} (hχ : 0 < χ)
    (hs : F.SparseAt d X E γ) (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (hp : d.prob (fun i => F.fault E I i x) ≤ θ) :
    F.kernel d χ x y ≤ (γ + θ) / χ := by
  apply div_le_div_of_nonneg_right _ hχ.le
  refine le_trans ?_ (add_le_add (hs x hx y hy hxy) hp)
  rw [FiniteLaw.prob, ← d.mean_add]
  apply d.mean_mono
  intro i
  by_cases he : x ∈ E i
  · rw [flag_of_true (show F.fault E I i x from .inl he)]
    exact (F.joint_le_one _ _ _).trans
      (le_add_of_nonneg_left (mul_nonneg (flag_nonneg _) (F.joint_nonneg _ _ _)))
  · rw [flag_of_true he, one_mul]
    exact le_add_of_nonneg_right (flag_nonneg _)

omit [DecidableEq σ] [Fintype σ] in
/-- B7.4.6. All entries at a retained root are uniformly close to the
corresponding unit vector on the chart. -/
theorem kernel_unit {x y : σ} {γ : ℝ}
    (hr : F.Retention d χ δ) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hθ : 0 ≤ θ)
    (hs : F.SparseAt d X E γ) (hx : x ∈ X) (hy : y ∈ X)
    (hp : d.prob (fun i => F.fault E I i x) ≤ θ) :
    |F.kernel d χ x y - flag (x = y)| ≤ (γ + θ + δ) / χ := by
  by_cases hxy : x = y
  · subst y
    rw [flag_of_true rfl, F.kernel_diag, div_sub_one hr.pos.ne', abs_div, abs_of_pos hr.pos]
    apply div_le_div_of_nonneg_right _ hr.pos.le
    rw [abs_le]
    constructor <;> linarith [hr.lo x, hr.hi x]
  · rw [flag_of_false hxy, sub_zero, abs_of_nonneg (F.kernel_nonneg d hr.pos.le _ _)]
    exact (kernel_off hr.pos hs hx hy hxy hp).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hδ) hr.pos.le)

end Cerny.Cells
