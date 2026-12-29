module

public import Cerny.ChartLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

/-!
# Case B, Part 6.1. Entropy increase under a finite mixture

A scalar lower bound by the squared difference of square roots yields
a linear test against the full ℓ¹ distance with a quadratic penalty.
The test applies to all components of a mixture having positive weight.
-/

@[expose] public section

noncomputable section

namespace Cerny.FiniteLaw

open Real

theorem log_sqrt_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < x → 0 < y) :
    (√x - √y)^2 ≤ x * log x - x * log y - x + y := by
  rcases hx.eq_or_lt with he | hx'
  · rw [← he]
    simp [Real.sq_sqrt hy]
  have hy' := h hx'
  have hsx := Real.sqrt_pos.mpr hx'
  have hsy := Real.sqrt_pos.mpr hy'
  have hlog := Real.log_le_sub_one_of_pos (div_pos hsy hsx)
  rw [Real.log_div hsy.ne' hsx.ne', Real.log_sqrt hy, Real.log_sqrt hx] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hx
  have he : x * (√y / √x) = √x * √y := by
    rw [← mul_div_assoc, div_eq_iff hsx.ne', mul_right_comm, ← sq, Real.sq_sqrt hx]
  rw [mul_sub x (√y / √x), he] at hmul
  linarith only [hmul, Real.sq_sqrt hx, Real.sq_sqrt hy]

theorem abs_log_test {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < x → 0 < y) (a : ℝ) :
    -x * log x + a * |x - y| ≤
      -x * log y - x + y + a ^ 2 / 2 * (x + y) := by
  have hgap := log_sqrt_gap hx hy h
  have he : |x - y| = |√x - √y| * (√x + √y) := by
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg x) (sqrt_nonneg y)), ← abs_mul,
      mul_comm (√x - √y), ← sq_sub_sq, sq_sqrt hx, sq_sqrt hy]
  have h₁ : (√x + √y)^2 ≤ 2 * (x + y) := by
    linarith only [sq_nonneg (√x - √y), sq_sqrt hx, sq_sqrt hy]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg a)
  have h₃ := sq_nonneg (2 * |√x - √y| - a * (√x + √y))
  rw [he]
  linarith only [hgap, h₂, h₃, sq_abs (√x - √y)]

variable {σ Ω : Type*} [Fintype σ] [Fintype Ω]

def entropy (d : FiniteLaw σ) : ℝ := ∑ x, -d.wt x * log (d.wt x)

theorem entropy_nonneg (d : FiniteLaw σ) : 0 ≤ d.entropy := by
  apply Finset.sum_nonneg
  intro x _
  have h1 : d.wt x ≤ 1 := (Finset.single_le_sum (f := d.wt)
    (fun y _ => d.nonneg y) (Finset.mem_univ x)).trans_eq d.sum_eq_one
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (d.nonneg x))
    (log_nonpos (d.nonneg x) h1)

/-- Test one probability law against another of larger support. -/
theorem entropy_test (p q : FiniteLaw σ) (h : ∀ x, 0 < p.wt x → 0 < q.wt x) (a : ℝ) :
    p.entropy + a * p.lone q ≤ p.mean (fun x => -log (q.wt x)) + a ^ 2 := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    abs_log_test (p.nonneg x) (q.nonneg x) (h x) a)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    p.sum_eq_one, q.sum_eq_one] at he
  simp only [entropy, lone, mean, mul_neg, neg_mul] at he ⊢
  linarith only [he]

/-- The entropy is bounded by the logarithm of the size of any
finite support. -/
theorem entropy_le_log_card [DecidableEq σ] (d : FiniteLaw σ)
    (S : Finset σ) (hs : S.Nonempty) (h : ∀ x, 0 < d.wt x → x ∈ S) :
    d.entropy ≤ log S.card := by
  have hc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  let q := uniformOn S hs
  have hpos (x : σ) (hx : 0 < d.wt x) : 0 < q.wt x := by
    simp only [q, uniformOn, ite_eq_left (h x hx)]
    exact inv_pos.mpr hc
  have he := d.entropy_test q hpos 0
  rw [zero_mul, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at he
  apply he.trans_eq
  rw [← d.mean_const (log S.card)]
  apply Finset.sum_congr rfl
  intro x _
  rcases (d.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  simp only [q, uniformOn, ite_eq_left (h x hx), log_inv, neg_neg]

/-- Weighted entropy improvement, including zero weights. -/
theorem entropy_mixture_gain (d : FiniteLaw Ω) (P : Ω → FiniteLaw σ) (a : ℝ) :
    d.mean (fun i => (P i).entropy) +
      a * d.mean (fun i => (P i).lone (d.mixture P)) ≤
      (d.mixture P).entropy + a ^ 2 := by
  let q := d.mixture P
  have he (i : Ω) (hi : 0 < d.wt i) (x : σ) (hx : 0 < (P i).wt x) : 0 < q.wt x :=
    (mul_pos hi hx).trans_le (Finset.single_le_sum (f := fun j => d.wt j * (P j).wt x)
      (fun j _ => mul_nonneg (d.nonneg j) ((P j).nonneg x)) (Finset.mem_univ i))
  have hm : d.mean (fun i => (P i).entropy + a * (P i).lone q) ≤
      d.mean (fun i => (P i).mean (fun x => -log (q.wt x)) + a ^ 2) := by
    apply Finset.sum_le_sum
    intro i _
    rcases (d.nonneg i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left ((P i).entropy_test q (he i hi) a) hi.le
  rw [mean_add, mul_mean, mean_add, mean_const, ← mean_mixture] at hm
  simpa only [q, entropy, mean, neg_mul, mul_neg] using hm

end Cerny.FiniteLaw
