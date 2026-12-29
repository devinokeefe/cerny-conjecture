module

public import Cerny.RecordsCalibrationLimit

/-!
# S2. A nonintegral quotient has a positive reading cost
-/

@[expose] public section

namespace Cerny.Stat

open Cerny.Scale Cerny.Chart

theorem gap_point {q j t g a : ℝ} (hq : 0 ≤ q) (hj : 0 ≤ j)
    (hg : ∀ k : ℕ, g ≤ |(k : ℝ) - t|) (k : ℕ) :
    q * j * g - |q * j * t - 1| ≤
      q * |a - j * k| + |q * a - 1| := by
  have h₁ := mul_le_mul_of_nonneg_left (hg k) (mul_nonneg hq hj)
  rw [← abs_of_nonneg (mul_nonneg hq hj), ← abs_mul, mul_sub, abs_of_nonneg (mul_nonneg hq hj)] at h₁
  have h₂ := abs_sub_le (q * j * k) (q * a) (q * j * t)
  have h₃ := abs_sub_le (q * a) 1 (q * j * t)
  rw [abs_sub_comm 1] at h₃
  have ha : |q * j * k - q * a| = q * |a - j * k| := by
    rw [abs_sub_comm, mul_assoc q j, ← mul_sub, abs_mul, abs_of_nonneg hq]
  rw [ha] at h₂
  linarith only [h₁, h₂, h₃]

variable {ι : Type*} {n : ℕ}

/-- S2.37. Push the rounded indicator through the terminal word.
The count on each terminal label is then a nonnegative integer. -/
theorem gap_total (A : DFA ι (Fin n)) (s : List ι)
    (T : Finset (Fin n)) (b : Fin n → ℝ) {q j t g : ℝ}
    (hq : 0 ≤ q) (hj : 0 ≤ j) (hg : ∀ k : ℕ, g ≤ |(k : ℝ) - t|) :
    (q * j * g - |q * j * t - 1|) * A.rank s ≤
      q * massAbs (b - j • setRow T) +
      ∑ x, |q * A.pushRow s b x - setRow (A.fullImage s) x| := by
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (push_lone A s b (j • setRow T)) hq) le_rfl)
  rw [massAbs, Finset.mul_sum, ← Finset.sum_add_distrib, DFA.rank]
  rw [mul_comm _ (↑(A.fullImage s).card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (A.fullImage s)) (fun _ _ _ => by positivity))
  apply Finset.sum_le_sum
  intro x hx
  have he : A.pushRow s (setRow T) x = ((A.hits T s {x}).card : ℝ) := by
    change counts A T s x = _
    rw [counts_apply, ← A.sum_flag_hits]
    simp only [Finset.mem_singleton]
  rw [Pi.sub_apply, map_smul, Pi.smul_apply, smul_eq_mul, he, setRow, ite_eq_left hx]
  exact gap_point hq hj hg _

end Cerny.Stat
