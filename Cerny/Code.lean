module

public import Cerny.CodeReadout

/-!
# Case B, Part 7. A visible integral code

The data for this theorem are a fixed terminal partition, a common
sparse-pair law, the physical cap, and the aggregate error on each
mask. Every row receives one integral correction and all measurements
use the original law. The choices of cutoffs are explicit hypotheses.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

/-- Numerical conditions for the two reweighted checks, low-dimensional
approximation, rounding, and simultaneous removal.

`D` is the number of exceptional origins per draw. `J` is the bound on
the number of cells removed by leverage. `P`, `Q`, `U` bound labels lost
at the three cuts, `m` and `l` specify the truncation and iteration, and
`r + 1` and `M` give the final dimension and absolute mass bounds. -/
structure CodeBudget (n D J P Q U m l r M : ℕ) (χ δ γ θ ζ κ H A B : ℝ) : Prop where
  delta : 0 ≤ δ
  sparse : 0 ≤ γ
  fault : 0 < θ
  accuracy : 0 < ζ
  norm : 0 ≤ κ
  cap : 0 ≤ H
  mask : 0 ≤ A
  approximation : 0 ≤ B
  retention : 1 / 2 + θ ≤ χ - δ
  first : (D : ℝ) ≤ P * θ
  energy : (P : ℝ) + n * ((2 * γ) * (2 * H)) ≤ m * κ
  weak : (n : ℝ)^2 * κ^l ≤ 1
  cost : Code.accumulated (1 + 2 * H) (2 * H * A) l + 1 ≤ B
  leverage : ((((l * (m + 1) : ℕ) : ℝ) + 1) * (B + A)^2) ≤ J * ζ^2
  second : (D : ℝ) + J * H ≤ Q * θ
  rounding : (ζ + 2 * γ * B) * H + ζ < 1
  third : (D : ℝ) + ((J + Q : ℕ) : ℝ) * H ≤ U * θ
  final_energy : 2 * ((U : ℝ) + n * ((2 * γ) * (2 * H))) ≤ (r : ℝ)
  mass : 2 * B ≤ (M : ℝ)

variable {σ ι Ω : Type*} [Fintype σ] [Fintype ι] [Fintype Ω] [DecidableEq σ]
    {F : Cells Ω σ ι} {d : FiniteLaw Ω} {X : Finset σ}
    {valid : (σ → ℝ) → Prop} {E : Ω → Finset σ}
    {D J P Q U m l r M : ℕ} {χ δ γ θ ζ κ H A B : ℝ}

/-- B7.3.12. All approximation and simultaneous rounding steps combined. -/
theorem CodeBudget.exact
    (h : CodeBudget (Fintype.card σ) D J P Q U m l r M χ δ γ θ ζ κ H A B)
    (hr : F.Retention d χ δ) (hs : F.SparseAt d X E γ)
    (he : ∀ i, (E i).card ≤ D) (hcell : ∀ i t, F.read i t (setRow X) ≤ H)
    (hm : MaskConditions F X valid A) :
    ∃ (v : (σ → ℝ) → σ → ℝ) (I : Ω → Finset ι),
      (∀ i, (I i).card ≤ J + Q) ∧ ExactCode F X valid v (2 * B) I := by
  let I₀ : Ω → Finset ι := fun _ => ∅
  have hi₀ (i : Ω) : (I₀ i).card ≤ 0 := by simp [I₀]
  obtain ⟨Y, w, hY, _, hw, _⟩ :=
    Cells.trim_and_normalize (J' := P) hr h.fault h.retention h.sparse hs he hi₀ h.cap hcell
      (by simpa using h.first)
  have hγ := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.sparse
  obtain ⟨V, T, hV, ht, htX, htB⟩ := hw.approximants hm hγ h.cap hcell h.norm
    ((add_le_add (Nat.cast_le.mpr hY) le_rfl).trans h.energy) h.weak
  have hsize : ((finrank ℝ V : ℝ) + 1) * (B + A)^2 ≤ J * ζ^2 :=
    (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hV) le_rfl)
      (sq_nonneg _)).trans h.leverage
  obtain ⟨I, hi, happ⟩ := ApproxCode.of_space hm h.accuracy V ht htX
    (fun b hb => (htB b hb).trans h.cost) hsize
  exact ⟨_, happ.round hm hr h.fault h.retention h.sparse hs he hi h.cap hcell
    h.second h.accuracy.le h.approximation h.rounding⟩

/-- B7.4.10. One common code, chosen before the insertion or any history
witnesses are used. -/
theorem CodeBudget.visible
    (h : CodeBudget (Fintype.card σ) D J P Q U m l r M χ δ γ θ ζ κ H A B)
    (hr : F.Retention d χ δ) (hs : F.SparseAt d X E γ)
    (he : ∀ i, (E i).card ≤ D) (hcell : ∀ i t, F.read i t (setRow X) ≤ H)
    (hm : MaskConditions F X valid A) :
    ∃ (V : Submodule ℝ (σ → ℝ)) (Y : Finset σ) (err : (σ → ℝ) → σ → ℝ),
      Y ⊆ X ∧ (X \ Y).card ≤ U ∧ finrank ℝ V ≤ r + 1 ∧
      IntegralCode X valid M err V ∧
      VisibleReadout Y valid err (F.kernel d χ)
        (readingError χ δ γ θ A (2 * B)) ((H + 1) / χ) := by
  obtain ⟨v, I, hi, hv⟩ := h.exact hr hs he hcell hm
  obtain ⟨Y, w, hY, hp, hw, hu⟩ :=
    Cells.trim_and_normalize hr h.fault h.retention h.sparse hs he hi h.cap hcell h.third
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  obtain ⟨V, hV, hspan⟩ := hw.calibrated_span (mul_nonneg htwo h.sparse) h.cap hcell
    ((mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hY) le_rfl) htwo).trans
      h.final_energy)
  refine ⟨V, Y, fun b => b - v b, hw.sub, hY, hV, ?_,
    hv.visible hm hr h.delta h.sparse h.fault.le hs h.cap hcell
      (mul_nonneg htwo h.approximation) h.mask hw.sub hp⟩
  refine ⟨fun b hb => support_sub (hm.support hb) (hv.support b hb),
    fun b hb => (hm.integral b hb).sub (hv.integral b hb),
    fun b hb => (hv.mass b hb).trans h.mass, ?_⟩
  intro b hb
  rw [sub_sub_cancel]
  refine hspan _ (hv.support b hb) ?_
  intro i x hx t hit
  exact hv.read b hb i t (fun hmem => (hu i x hx).2 (.inr ⟨t, hmem, hit⟩))

end Cerny
