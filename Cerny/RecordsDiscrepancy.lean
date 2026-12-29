module

public import Cerny.RecordsCalibrated

/-!
# S2. Discrepancy of the integer count row

The discrepancy is Lipschitz in its initial row. If the requested
scale misses all integers, each occupied coordinate contributes at
least the distance to the closest integer.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Chart Cerny.Stat

universe u

variable {n H b d d₀ : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {B : List ι}
    {Ω Λ : Type} [Fintype Ω] [Fintype Λ] {α δ : ℝ}
    {p : FiniteLaw Ω} {W : Ω → List ι}

theorem discrepancy_eq (A : DFA ι (Fin n)) (B : List ι) (μ : Fin n → ℝ) (j : ℝ)
    (X : Draw ι) :
    discrepancy A B μ j X = X.law.mean (fun i => ∑ x,
      |A.pushRow (X.word i) μ x - j * flag (x ∈ A.act (A.fullImage B) (X.word i))|) :=
  (X.law.mean_sum Finset.univ (fun x i =>
    |A.pushRow (X.word i) μ x - j * flag (x ∈ A.act (A.fullImage B) (X.word i))|)).symm

theorem discrepancy_compare (A : DFA ι (Fin n)) (B : List ι) (μ ν : Fin n → ℝ)
    (j : ℝ) (X : Draw ι) :
    discrepancy A B μ j X ≤ discrepancy A B ν j X + massAbs (ν - μ) := by
  rw [discrepancy_eq, discrepancy_eq, ← X.law.mean_const (massAbs _), ← X.law.mean_add]
  apply X.law.mean_mono
  intro i
  apply le_trans _ (add_le_add le_rfl (push_lone A (X.word i) ν μ))
  rw [massAbs, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [Pi.sub_apply, abs_sub_comm (A.pushRow _ ν x) (A.pushRow _ μ x), add_comm]
  exact abs_sub_le (A.pushRow (X.word i) μ x) (A.pushRow (X.word i) ν x) _

theorem discrepancy_gap (A : DFA ι (Fin n)) (B : List ι) (X : Draw ι)
    {g j : ℝ} (hg : ∀ k : ℕ, g ≤ |(k : ℝ) - j|) :
    g * X.imageRank A (A.fullImage B) ≤ discrepancy A B (setRow (A.fullImage B)) j X := by
  rw [discrepancy_eq, Draw.imageRank, Draw.mean, ← X.law.mul_mean]
  apply X.law.mean_mono
  intro i
  let U := A.fullImage B
  let v := X.word i
  let Y := A.act U v
  have hstep (x : Fin n) : g * flag (x ∈ Y) ≤ |counts A U v x - j * flag (x ∈ Y)| := by
    by_cases hx : x ∈ Y
    · have he : counts A U v x = ((A.hits U v {x}).card : ℝ) := by
        rw [counts_apply, ← A.sum_flag_hits]
        simp only [Finset.mem_singleton]
      rw [flag, ite_eq_left hx, mul_one, mul_one, he]
      exact hg _
    · rw [flag, ite_eq_right hx, mul_zero, mul_zero]
      exact abs_nonneg _
  have htotal : ∑ x, flag (x ∈ Y) = (Y.card : ℝ) := by
    have he (x : Fin n) : flag (x ∈ Y) = setRow Y x := by
      by_cases h : x ∈ Y <;> simp [h, setRow, flag]
    simp only [he, sum_setRow]
  change g * (Y.card : ℝ) ≤ ∑ x, |counts A U v x - j * flag (x ∈ Y)|
  rw [← htotal, Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _ => hstep x)

end Cerny.Scale
