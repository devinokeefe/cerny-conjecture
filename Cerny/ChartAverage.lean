module

public import Cerny.ChartInteger
public import Cerny.CodePhysical

/-!
# Case B, Part 6.3. The averaged row on the return image

The row is kept at its actual mass, the size of R. The integer-ratio
error and the distance between the two probability laws control its
scaled discrepancy from the indicator of X.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]

def meanCounts (A : DFA α σ) (R : Finset σ) (d : FiniteLaw Ω) (W : Ω → List α)
    (x : σ) : ℝ := d.mean fun i => counts A R (W i) x

variable {A : DFA α σ} {R X : Finset σ} {d : FiniteLaw Ω} {W : Ω → List α}

theorem meanCounts_eq (A : DFA α σ) {R : Finset σ} (hr : R.Nonempty)
    (d : FiniteLaw Ω) (W : Ω → List α) (x : σ) :
    meanCounts A R d W x = R.card * (A.wordLaw d W (FiniteLaw.uniformOn R hr)).wt x := by
  have hr' : (R.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hr)).ne'
  simp only [meanCounts, counts_apply, DFA.wt_wordLaw, FiniteLaw.mean_uniformOn]
  rw [FiniteLaw.mul_mean, ← mul_assoc, mul_inv_cancel₀ hr', one_mul]

theorem setRow_eq {X : Finset σ} (hx : X.Nonempty) (x : σ) :
    setRow X x = X.card * (FiniteLaw.uniformOn X hx).wt x := by
  have hc : (X.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hx)).ne'
  by_cases h : x ∈ X <;> simp [setRow, FiniteLaw.uniformOn, h, hc]

theorem meanCounts_error (hr : R.Nonempty) (hx : X.Nonempty) (k : ℕ) {ε : ℝ}
    (hm : (A.wordLaw d W (FiniteLaw.uniformOn R hr)).lone (FiniteLaw.uniformOn X hx) ≤ ε) :
    ∑ x, |k * meanCounts A R d W x - setRow X x| ≤
      |(k : ℝ) * R.card - X.card| + X.card * ε := by
  let p := A.wordLaw d W (FiniteLaw.uniformOn R hr)
  let q := FiniteLaw.uniformOn X hx
  have hstep (x : σ) : |k * meanCounts A R d W x - setRow X x| ≤
      |(k : ℝ) * R.card - X.card| * p.wt x + X.card * |p.wt x - q.wt x| := by
    rw [meanCounts_eq A hr, setRow_eq hx]
    have he : (k : ℝ) * (R.card * p.wt x) - X.card * q.wt x =
        (k * (R.card : ℝ) - X.card) * p.wt x + X.card * (p.wt x - q.wt x) := by ring
    change |(k : ℝ) * (R.card * p.wt x) - X.card * q.wt x| ≤ _
    rw [he]
    apply (abs_add_le _ _).trans_eq
    rw [abs_mul, abs_mul (X.card : ℝ), abs_of_nonneg (p.nonneg x),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X.card)]
  apply (Finset.sum_le_sum (fun x _ => hstep x)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.sum_eq_one, mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))

end Cerny.Chart
