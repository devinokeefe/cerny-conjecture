module

public import Cerny.RecordsReplay
public import Cerny.PhaseAppendLoss

/-!
# S2. A quantitative calibration inequality

The scale j can be any nonnegative real. Its sole error beyond the
independent replay loss is the mismatch of the two total masses.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Chart Cerny.Stat

universe u

variable {n H b d d₀ : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {B : List ι}
    {Ω Λ : Type} [Fintype Ω] [Fintype Λ] {α δ : ℝ}
    {p : FiniteLaw Ω} {W : Ω → List ι}

theorem scale_error {m q j : ℝ} (hj : 0 ≤ j) (y : Fin n → ℝ)
    (hy : ∀ x, 0 ≤ y x) (hm : ∑ x, y x = m) (Y : Finset (Fin n)) :
    (∑ x, |y x - j * flag (x ∈ Y)|) ≤ m * |1 - j * q| +
      j * ∑ x, |q * y x - setRow Y x| := by
  have hs (x : Fin n) : |y x - j * flag (x ∈ Y)| ≤
      y x * |1 - j * q| + j * |q * y x - setRow Y x| := by
    have hf : flag (x ∈ Y) = setRow Y x := by
      by_cases h : x ∈ Y <;> simp [flag, setRow, h]
    have he : y x - j * flag (x ∈ Y) =
        y x * (1 - j * q) + j * (q * y x - setRow Y x) := by rw [hf]; ring
    rw [he]
    apply (abs_add_le _ _).trans_eq
    rw [abs_mul, abs_mul j, abs_of_nonneg (hy x), abs_of_nonneg hj]
  apply (Finset.sum_le_sum (fun x _ => hs x)).trans_eq
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hm]

def discrepancy (A : DFA ι (Fin n)) (B : List ι) (μ : Fin n → ℝ) (j : ℝ)
    (X : Draw ι) : ℝ :=
  ∑ x, X.law.mean fun i =>
    |A.pushRow (X.word i) μ x - j * flag (x ∈ A.act (A.fullImage B) (X.word i))|

theorem discrepancy_nonneg (A : DFA ι (Fin n)) (B : List ι) (μ : Fin n → ℝ) (j : ℝ)
    (X : Draw ι) : 0 ≤ discrepancy A B μ j X :=
  Finset.sum_nonneg (fun _ _ => X.law.mean_nonneg fun _ => abs_nonneg _)

namespace FullInput

variable (f : FullInput A B H b d d₀ α δ p W)
include f

theorem calibration {p₀ : ℝ} {S : List (List ι)} (h : f.program.Optimal p₀ S)
    (j : ℝ) (hj : 0 ≤ j) :
    let X := run f.program.G S
    let C := p₀ * ((b : ℝ) + charge b S)
    discrepancy A B (referenceRow A B p W) j X ≤
      |(A.rank B : ℝ) - j * f.program.rank S| + j * (1 + 2 * C) := by
  intro X C
  let T := fun i => A.act (A.fullImage B) (X.word i)
  let μ := referenceRow A B p W
  let q := mass X.law T / A.rank B
  let m := (A.rank B : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (A.rank_pos B)
  have hc := f.replay X.law X.word C (f.repeat_loss h)
  have step (i : X.Ω) :
      (∑ x, |A.pushRow (X.word i) μ x - j * flag (x ∈ T i)|) ≤
      m * |1 - j * q| + j * ∑ x, |q * A.pushRow (X.word i) μ x - setRow (T i) x| :=
    scale_error hj _ (push_nonneg A (fun _ => reference_nonneg _) (X.word i))
      ((A.pushRow_sum _ _).trans reference_sum) _
  have hstep := X.law.mean_mono step
  rw [FiniteLaw.mean_add, FiniteLaw.mean_const, FiniteLaw.mul_mean] at hstep
  have heq : m * |1 - j * q| = |(A.rank B : ℝ) - j * f.program.rank S| := by
    calc
      _ = |m * (1 - j * q)| := by rw [abs_mul, abs_of_nonneg hm.le]
      _ = _ := by
        congr 1
        change m * (1 - j * (mass X.law T / m)) = m - j * mass X.law T
        field_simp
  unfold discrepancy
  rw [← X.law.mean_sum Finset.univ (fun x i => |A.pushRow (X.word i) μ x -
    j * flag (x ∈ T i)|)]
  exact hstep.trans (add_le_add heq.le (mul_le_mul_of_nonneg_left hc hj))

end FullInput

end Cerny.Scale
