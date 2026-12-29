module

public import Cerny.CodeExact

/-!
# Case B, §7.3. Common calibration after rounding

First exclude the cells where a low-dimensional estimate is inaccurate
for at least one mask. Then discard all cells meeting an exceptional
root. The two exclusions depend on the draw but never on the mask.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

variable {σ ι Ω : Type*} [Fintype σ] [Fintype ι] [Fintype Ω] [DecidableEq σ]
    {F : Cells Ω σ ι} {d : FiniteLaw Ω} {X Y : Finset σ}
    {I : Ω → Finset ι} {E : Ω → Finset σ}
    {valid : (σ → ℝ) → Prop} {T : (σ → ℝ) → σ → ℝ}
    {γ θ ζ χ δ B M H : ℝ} {J J' D : ℕ}

/-- One family of approximations with one list of excluded cells. -/
structure ApproxCode (F : Cells Ω σ ι) (X : Finset σ)
    (valid : (σ → ℝ) → Prop) (T : (σ → ℝ) → σ → ℝ)
    (B ζ : ℝ) (I : Ω → Finset ι) : Prop where
  support : ∀ b, valid b → rowSupport (T b) ⊆ X
  mass : ∀ b, valid b → massAbs (T b - b) ≤ B
  read : ∀ b, valid b → ∀ i t, t ∉ I i → |F.read i t (T b) - 1| ≤ ζ

/-- Only the exact readings of rounded rows, the absolute mass bound,
and integrality are retained after this stage. -/
structure ExactCode (F : Cells Ω σ ι) (X : Finset σ)
    (valid : (σ → ℝ) → Prop) (v : (σ → ℝ) → σ → ℝ)
    (M : ℝ) (I : Ω → Finset ι) : Prop where
  support : ∀ b, valid b → rowSupport (v b) ⊆ X
  integral : ∀ b, valid b → IntegralRow (v b)
  mass : ∀ b, valid b → massAbs (b - v b) ≤ M
  read : ∀ b, valid b → ∀ i t, t ∉ I i → F.read i t (v b) = 1

omit [Fintype Ω] [DecidableEq σ] in
/-- B7.3.9. Extract the common low-dimensional test exclusions. -/
theorem ApproxCode.of_space
    (hm : MaskConditions F X valid M) (hζ : 0 < ζ)
    (V : Submodule ℝ (σ → ℝ)) (ht : ∀ b, T b ∈ V)
    (hs : ∀ b, rowSupport (T b) ⊆ X)
    (he : ∀ b, valid b → massAbs (T b - b) ≤ B)
    (hsize : ((finrank ℝ V : ℝ) + 1) * (B + M)^2 ≤ J * ζ^2) :
    ∃ I : Ω → Finset ι, (∀ i, (I i).card ≤ J) ∧ ApproxCode F X valid T B ζ I := by
  choose I hi hu using fun i => F.uniform_discrepancy i V (B + M) hζ.le
  refine ⟨I, fun i => Nat.cast_le.mp
    (le_of_mul_le_mul_right ((hi i).trans hsize) (sq_pos_of_pos hζ)), ?_⟩
  refine ⟨fun b _ => hs b, he, ?_⟩
  intro b hb i
  exact hu i _ (ht b) ((F.discrepancy_le i _ b).trans
    (add_le_add (he b hb) (hm.error b hb i)))

/-- B7.3.10. Trim the chart once and normalize the surviving checks. -/
theorem Cells.trim_and_normalize (hr : F.Retention d χ δ) (hθ : 0 < θ)
    (hprob : 1 / 2 + θ ≤ χ - δ) (hγ : 0 ≤ γ) (hs : F.SparseAt d X E γ)
    (hE : ∀ i, (E i).card ≤ D) (hI : ∀ i, (I i).card ≤ J)
    (hH : 0 ≤ H) (hcap : ∀ i t, F.read i t (setRow X) ≤ H)
    (hsize : (D : ℝ) + J * H ≤ J' * θ) :
    ∃ (Y : Finset σ) (w : Ω → σ → ℝ), (X \ Y).card ≤ J' ∧
      (∀ x ∈ Y, d.prob (fun i => F.fault E I i x) ≤ θ) ∧
      Checks F d X Y (2 * γ) w ∧ (∀ i x, w i x ≠ 0 → F.usable E I x i) := by
  obtain ⟨Y, hY, hnum, hx⟩ := F.trim_faults d hE hI hH hcap θ
  obtain ⟨w, hw, hu⟩ := Cells.conditional_weights hr hprob hγ hs hY hx
  exact ⟨Y, w, Nat.cast_le.mp (le_of_mul_le_mul_right (hnum.trans hsize) hθ), hx, hw, hu⟩

/-- B7.3.11. Exact simultaneous readings after deleting at most J' more
cells on each realization. -/
theorem ApproxCode.round
    (h : ApproxCode F X valid T B ζ I) (hm : MaskConditions F X valid M)
    (hr : F.Retention d χ δ) (hθ : 0 < θ) (hprob : 1 / 2 + θ ≤ χ - δ)
    (hγ : 0 ≤ γ) (hs : F.SparseAt d X E γ)
    (hE : ∀ i, (E i).card ≤ D) (hI : ∀ i, (I i).card ≤ J)
    (hH : 0 ≤ H) (hcap : ∀ i t, F.read i t (setRow X) ≤ H)
    (hsize : (D : ℝ) + J * H ≤ J' * θ)
    (hζ : 0 ≤ ζ) (hB : 0 ≤ B) (hsmall : (ζ + 2 * γ * B) * H + ζ < 1) :
    ∃ I' : Ω → Finset ι, (∀ i, (I' i).card ≤ J + J') ∧
      ExactCode F X valid (fun b => roundRow (T b)) (2 * B) I' := by
  classical
  obtain ⟨Y, w, hY, _, hw, hu⟩ :=
    Cells.trim_and_normalize hr hθ hprob hγ hs hE hI hH hcap hsize
  let I' := fun i => I i ∪ F.touched i (X \ Y)
  have hγ' := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hγ
  have hε := add_nonneg hζ (mul_nonneg hγ' hB)
  refine ⟨I', fun i => (Finset.card_union_le _ _).trans
      (Nat.add_le_add (hI i) ((F.card_touched_le _ _).trans hY)), ?_⟩
  refine ⟨fun b hb => roundRow_support (h.support b hb), fun _ _ => roundRow_integral _,
    fun b hb => (roundRow_error _ (hm.integral b hb)).trans
      (mul_le_mul_of_nonneg_left (h.mass b hb) (by norm_num)), ?_⟩
  intro b hb i t ht
  apply Cells.rounded_read (h.support b hb) (hcap i t)
    (fun hmem => ht (Finset.mem_union_right _ hmem)) hε _
    (h.read b hb i t (fun hmem => ht (Finset.mem_union_left _ hmem))) hsmall
  intro x hx
  refine le_trans ?_ (add_le_add (le_refl ζ) (mul_le_mul_of_nonneg_left (h.mass b hb) hγ'))
  apply hw.round_bound hγ' (h.support b hb) (hm.support hb) (hm.integral b hb) hx
  intro j hj s hs
  exact h.read b hb j s (fun hmem => (hu j x hj).2 (.inr ⟨s, hmem, hs⟩))

end Cerny
