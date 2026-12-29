module

public import Cerny.CodeCalibrate
public import Cerny.CodeMeasure
public import Cerny.CorrectionEstimate
public import Cerny.RecordsLaw

/-!
# Case B, §7.4. The common visible readout

The affine intercept cancels on subtracting two measurements. All estimates
hold simultaneously at the same roots, including on masks chosen after
observing an independent suffix.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ ι Ω : Type*} [Fintype σ] [Fintype ι] [Fintype Ω]
    {X Y : Finset σ} {a b : σ → ℝ}

/-- B7.4.7. The missing diagonal is compensated by a point evaluation. -/
theorem measurement_correction (x : σ) (K : σ → σ → ℝ) (a b : σ → ℝ) :
    measurement K x b - (b - a) x =
      measurement K x a + ∑ y, (b - a) y * (K x y - flag (x = y)) := by
  have h := FiniteLaw.sum_flag_eval x (b - a)
  simp only [Pi.sub_apply] at h
  simp only [measurement, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hf : ∑ y, (b y - a y) * flag (x = y) = b x - a x := by
    simpa only [mul_comm] using h
  rw [hf]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- B7.4.8. Uniform error on a signed correction, using absolute mass. -/
theorem measurement_correction_le {x : σ} {K : σ → σ → ℝ} {D M ε : ℝ}
    (hs : rowSupport (b - a) ⊆ X) (hM : massAbs (b - a) ≤ M)
    (hD : 0 ≤ D) (hK : ∀ y ∈ X, |K x y - flag (x = y)| ≤ D)
    (he : |measurement K x a| ≤ ε) :
    |(b - a) x - measurement K x b| ≤ ε + M * D := by
  rw [abs_sub_comm, measurement_correction]
  refine (abs_add_le _ _).trans (add_le_add he ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM hD)
  rw [massAbs, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  rw [abs_mul]
  by_cases hy : y ∈ X
  · exact mul_le_mul_of_nonneg_left (hK y hy) (abs_nonneg _)
  · simp only [support_subset_iff.mp hs y hy, abs_zero, zero_mul, le_refl]

theorem support_sub {a b : σ → ℝ} (hb : rowSupport b ⊆ X) (ha : rowSupport a ⊆ X) :
    rowSupport (b - a) ⊆ X := by
  apply support_subset_iff.mpr
  intro x hx
  simp [support_subset_iff.mp hb _ hx, support_subset_iff.mp ha _ hx]

variable [DecidableEq σ] {F : Cells Ω σ ι} {d : FiniteLaw Ω}
    {I : Ω → Finset ι} {E : Ω → Finset σ}
    {valid : (σ → ℝ) → Prop} {v : (σ → ℝ) → σ → ℝ}
    {χ γ θ δ M B H : ℝ}

/-- Total uniform readout error for a rounded row. -/
def readingError (χ δ γ θ M B : ℝ) : ℝ :=
  θ * (B + M) / χ + B * ((γ + θ + δ) / χ)

/-- B7.4.9. The same retained kernel measures every admissible row on Y. -/
theorem ExactCode.visible
    (h : ExactCode F X valid v B I) (hm : MaskConditions F X valid M)
    (hr : F.Retention d χ δ) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ) (hθ : 0 ≤ θ)
    (hs : F.SparseAt d X E γ) (hH : 0 ≤ H)
    (hcap : ∀ i t, F.read i t (setRow X) ≤ H)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hY : Y ⊆ X)
    (hprob : ∀ x ∈ Y, d.prob (fun i => F.fault E I i x) ≤ θ) :
    VisibleReadout Y valid (fun b => b - v b) (F.kernel d χ)
      (readingError χ δ γ θ M B) ((H + 1) / χ) := by
  refine ⟨?_, fun b hb x => Cells.measurement_unit_le (hm.unit b hb) hr.pos hH hcap x⟩
  intro b hb x hx
  have hv (i : Ω) : massAbs (F.discrepancy i (v b)) ≤ B + M := by
    refine (F.discrepancy_le i _ b).trans (add_le_add ?_ (hm.error b hb i))
    have he : massAbs (v b - b) = massAbs (b - v b) :=
      Finset.sum_congr rfl (fun _ _ => abs_sub_comm _ _)
    exact he.trans_le (h.mass b hb)
  exact measurement_correction_le (support_sub (hm.support hb) (h.support b hb))
    (h.mass b hb) (div_nonneg (add_nonneg (add_nonneg hγ hθ) hδ) hr.pos.le)
    (fun _ hy => Cells.kernel_unit hr hδ hγ hθ hs (hY hx) hy (hprob x hx))
    (Cells.measurement_of_exact hr.pos (add_nonneg hB hM) hv (h.read b hb) x (hprob x hx))

end Cerny
