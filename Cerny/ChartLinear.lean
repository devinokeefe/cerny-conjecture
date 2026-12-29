module

public import Cerny.ChartCap

/-!
# Case B, Part 6.4. Mean terminal masses under a prepended mixer

The row m is the mean output of uniform R, scaled by its cardinality.
Starting from m followed by g gives one input law for the mixer, and
uniform R gives the other. Appending the terminal word contracts their
distance. The order of the two draws of W is explicit in the formulas.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    {A : DFA α σ} {R : Finset σ} {d : FiniteLaw Ω} {W : Ω → List α} {ε : ℝ}

theorem mean_terminal_mixing (hr : R.Nonempty) (hm : Mixer A d W ε) (g ℓ : List α) :
    ∑ y, |d.mean (fun i => A.pushRow (g ++ W i ++ ℓ) (meanCounts A R d W) y)
      - A.pushRow ℓ (meanCounts A R d W) y| ≤ R.card * ε := by
  let b := FiniteLaw.uniformOn R hr
  let c := A.wordLaw d (fun j => W j ++ g) b
  let V := fun i => W i ++ ℓ
  have he (y : σ) :
      d.mean (fun i => A.pushRow (g ++ W i ++ ℓ) (meanCounts A R d W) y) =
      R.card * (A.wordLaw d V c).wt y := by
    unfold c V b
    simp only [push_meanCounts, meanCounts_eq A hr, DFA.wt_wordLaw, DFA.mean_wordLaw,
      DFA.evalFrom_of_append, FiniteLaw.mul_mean]
  have he' (y : σ) : A.pushRow ℓ (meanCounts A R d W) y =
      R.card * (A.wordLaw d V b).wt y := by
    rw [push_meanCounts, meanCounts_eq A hr]
  apply le_trans _ (mul_le_mul_of_nonneg_left ((hm.suffix ℓ).inputs c b)
    (Nat.cast_nonneg (α := ℝ) R.card))
  rw [FiniteLaw.lone, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [he, he', ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

end Cerny.Chart
