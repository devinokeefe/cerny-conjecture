module

public import Cerny.ChartLinear
public import Cerny.ChartTerminal

/-!
# Case B, Part 6.4. Average terminal tangent bound

This is the fixed-prefix estimate in (6). The loss from the linear
term is at most r times the full ℓ¹ mixing error. The bound is uniform
in the prefix and independent of the cost of the terminal word.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {σ Ω : Type*} [Fintype σ] [Fintype Ω] {d : FiniteLaw Ω}
    {τ a b : ℝ}

theorem mean_gap_le {X : Ω → σ → ℝ} {Y : σ → ℝ}
    (hh : ∀ i, (∑ y, hinge τ (X i y)) - (∑ y, hinge τ (Y y)) ≤ a)
    (hm : ∑ y, |d.mean (fun i => X i y) - Y y| ≤ b) :
    d.mean (fun i => ∑ y, gap τ (X i y) (Y y)) ≤ a + b := by
  have hstep (y : σ) : d.mean (fun i => gap τ (X i y) (Y y)) ≤
      d.mean (fun i => hinge τ (X i y)) - hinge τ (Y y) +
        |d.mean (fun i => X i y) - Y y| := by
    simp only [gap, FiniteLaw.mean_sub, FiniteLaw.mean_const, FiniteLaw.mul_mean]
    rw [sub_eq_add_neg _ (slope _ _ * _)]
    exact add_le_add le_rfl (neg_slope_le _ _ _)
  rw [d.mean_sum Finset.univ (fun y i => gap τ (X i y) (Y y))]
  apply (Finset.sum_le_sum (fun y _ => hstep y)).trans
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  apply add_le_add _ hm
  have h := d.mean_le hh
  rw [FiniteLaw.mean_sub, FiniteLaw.mean_const,
    d.mean_sum Finset.univ (fun y i => hinge τ (X i y))] at h
  exact h

variable {α : Type*} [DecidableEq σ] {A : DFA α σ} {R : Finset σ}
    {W : Ω → List α} {ε p E : ℝ}

theorem Terminal.tangent (t : Terminal A R d W τ p E) (hr : R.Nonempty)
    (hm : Mixer A d W ε) (g : List α) {b : ℝ} (hb : b ≤ 1)
    (hg : ∀ i, p * (g ++ W i).length ≤ b) :
    d.mean (fun i => ∑ y,
      gap τ (A.pushRow (g ++ W i ++ t.ℓ) (meanCounts A R d W) y)
        (A.pushRow t.ℓ (meanCounts A R d W) y)) ≤
      3 * b + R.card * ε := by
  apply mean_gap_le _ (mean_terminal_mixing hr hm g t.ℓ)
  intro i
  exact (t.compare _ ((hg i).trans hb)).trans (mul_le_mul_of_nonneg_left (hg i) (by norm_num))

end Cerny.Chart
