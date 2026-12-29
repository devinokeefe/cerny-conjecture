module

public import Cerny.CodeFixed
public import Cerny.CodeWeights
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Case B, §7.3. Restriction to the chart and coordinatewise rounding

Rows are extended by zero outside the original chart. The approximating
space is restricted first so later estimates on companions only involve
distinct chart labels.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

variable {σ ι Ω : Type*} [Fintype σ] [DecidableEq σ]
    {X : Finset σ} {a b : σ → ℝ}

/-- Restrict coordinates by a linear map. -/
def restrictLinear (X : Finset σ) : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) where
  toFun := restrictRow X
  map_add' a b := by funext x; by_cases h : x ∈ X <;> simp [restrictRow, h]
  map_smul' c a := by funext x; by_cases h : x ∈ X <;> simp [restrictRow, h]

theorem restrictLinear_support (X : Finset σ) (a : σ → ℝ) :
    rowSupport (restrictLinear X a) ⊆ X :=
  fun _ hx => restrictRow_mem (mem_rowSupport.mp hx)

theorem restrictLinear_eq (h : rowSupport b ⊆ X) : restrictLinear X b = b := by
  change restrictRow X b = b
  funext x
  by_cases hx : x ∈ X
  · exact ite_eq_left hx
  · simp [restrictRow, hx, support_subset_iff.mp h _ hx]

theorem restricted_error (a : σ → ℝ) (h : rowSupport b ⊆ X) :
    massAbs (restrictLinear X a - b) ≤ massAbs (a - b) := by
  have he : restrictLinear X a - b = restrictLinear X (a - b) := by
    rw [map_sub, restrictLinear_eq h]
  rw [he]
  exact massAbs_restrict_le _ _

omit [Fintype σ] [DecidableEq σ] in
/-- One fixed integral rounding, independent of any witness. -/
def roundRow (a : σ → ℝ) (x : σ) : ℝ := (round (a x) : ℝ)

omit [Fintype σ] [DecidableEq σ] in
theorem roundRow_integral (a : σ → ℝ) : IntegralRow (roundRow a) :=
  fun _ => ⟨_, rfl⟩

omit [DecidableEq σ] in
theorem roundRow_support (h : rowSupport a ⊆ X) : rowSupport (roundRow a) ⊆ X := by
  apply support_subset_iff.mpr
  intro x hx
  simp [roundRow, support_subset_iff.mp h x hx]

omit [DecidableEq σ] in
/-- B7.3.2. The absolute correction mass is at most twice the original
approximation error. -/
theorem roundRow_error (a : σ → ℝ) (hb : IntegralRow b) :
    massAbs (b - roundRow a) ≤ 2 * massAbs (a - b) := by
  rw [massAbs, massAbs, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  obtain ⟨z, hz⟩ := hb x
  simp only [Pi.sub_apply, hz, roundRow]
  have h := abs_sub_le (z : ℝ) (a x) (round (a x) : ℝ)
  rw [abs_sub_comm (z : ℝ) (a x)] at h
  linarith [round_le (a x) z]

variable [Fintype Ω] [Fintype ι]
    {F : Cells Ω σ ι} {d : FiniteLaw Ω} {Y : Finset σ}
    {γ H M θ : ℝ} {w : Ω → σ → ℝ}

/-- The row assumptions in Part 7. Each incidence test is evaluated on
the same indicated row even if that row has many histories. -/
structure MaskConditions (F : Cells Ω σ ι) (X : Finset σ)
    (valid : (σ → ℝ) → Prop) (M : ℝ) : Prop where
  integral : ∀ b, valid b → IntegralRow b
  unit : ∀ b, valid b → UnitRowOn b X
  error : ∀ b, valid b → ∀ i, massAbs (F.discrepancy i b) ≤ M

variable {valid : (σ → ℝ) → Prop}

omit [DecidableEq σ] [Fintype Ω] in
theorem MaskConditions.support (h : MaskConditions F X valid M) (hb : valid b) :
    rowSupport b ⊆ X :=
  support_subset_iff.mpr (h.unit _ hb).outside

omit [DecidableEq σ] [Fintype Ω] in
theorem MaskConditions.score_le (h : MaskConditions F X valid M) (hb : valid b) :
    score b ≤ Fintype.card σ := by
  have hu := h.unit _ hb
  have hx (x : σ) : b x ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (hu.nonneg x) (hu.le_one x) 2
  simpa only [score, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] using
    Finset.sum_le_sum (s := Finset.univ) (fun x _ => hx x)

/-- B7.3.3. A common subspace of chart-supported approximations. -/
theorem Checks.approximants (h : Checks F d X Y γ w)
    (hmask : MaskConditions F X valid M) (hγ : 0 ≤ γ) (hH : 0 ≤ H)
    (hcell : ∀ i t, F.read i t (setRow X) ≤ H)
    {m l : ℕ} (hθ : 0 ≤ θ)
    (he : (X \ Y).card + Fintype.card σ * (γ * (2 * H)) ≤ m * θ)
    (hl : (Fintype.card σ : ℝ)^2 * θ^l ≤ 1) :
    ∃ (V : Submodule ℝ (σ → ℝ)) (T : (σ → ℝ) → σ → ℝ),
      finrank ℝ V ≤ l * (m + 1) ∧ (∀ b, T b ∈ V) ∧
      (∀ b, rowSupport (T b) ⊆ X) ∧
      ∀ b, valid b →
        massAbs (T b - b) ≤ Code.accumulated (1 + 2 * H) (2 * H * M) l + 1 := by
  obtain ⟨V, T, hv, ht, herr⟩ := Code.low_dim_approximation (setRow Y) (F.update d w X)
    hθ ((h.update_energy hγ hH hcell).trans he) (by linarith : 0 ≤ 1 + 2 * H)
    (h.update_mass hH hcell) hl (2 * H * M)
  refine ⟨V.map (restrictLinear X), fun b => restrictLinear X (T b),
    (Submodule.finrank_map_le _ _).trans hv, fun b => ⟨_, ht b, rfl⟩,
    fun _ => restrictLinear_support _ _, ?_⟩
  intro b hb
  have hs := hmask.support hb
  exact (restricted_error _ hs).trans (herr b (hmask.score_le hb)
    (h.affine_mass hs hH hcell (hmask.error b hb)))

end Cerny
