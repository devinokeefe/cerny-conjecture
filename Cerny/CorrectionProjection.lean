module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# S2(10). Convex potentials for small increments

A projection onto a short interval around one integer gives a convex
potential with an exact quadratic lower bound inside the interval.
Summing over the finitely many relevant integers avoids a periodic
smoothness argument.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse.Band

open Finset

/-- The interval radius is the square of the tunable parameter. -/
def project (θ k x : ℝ) := max (k - θ^2) (min x (k + θ^2))

def phi (θ k x : ℝ) := 2 * (project θ k x - k) * (x - k) - (project θ k x - k)^2

theorem project_mem (θ k x : ℝ) : |project θ k x - k| ≤ θ^2 := by
  unfold project
  rw [abs_le]
  constructor
  · linarith only [le_max_left (k - θ^2) (min x (k + θ^2))]
  · have h : k - θ^2 ≤ k + θ^2 := by linarith only [sq_nonneg θ]
    linarith only [max_le h (min_le_right x (k + θ^2))]

theorem project_fixed (θ k x : ℝ) (h : |x - k| ≤ θ^2) : project θ k x = x := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold project
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

theorem projection_gap (θ k x y : ℝ) :
    0 ≤ (y - project θ k y) * (project θ k y - project θ k x) := by
  obtain ⟨hl, hu⟩ := abs_le.mp (project_mem θ k x)
  rcases le_total y (k - θ^2) with hy | hy
  · have he : project θ k y = k - θ^2 := max_eq_left ((min_le_left _ _).trans hy)
    rw [he]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy) (by linarith)
  rcases le_total (k + θ^2) y with hy' | hy'
  · have he : project θ k y = k + θ^2 := by
      unfold project
      rw [min_eq_right hy', max_eq_right (by linarith [sq_nonneg θ])]
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr hy') (by linarith)
  rw [project_fixed θ k y (abs_le.mpr ⟨by linarith, by linarith⟩), sub_self, zero_mul]

/-- The error after linearization dominates the squared projected step. -/
theorem phi_gap (θ k x y : ℝ) :
    (project θ k y - project θ k x)^2 ≤
      phi θ k y - phi θ k x - 2 * (project θ k x - k) * (y - x) := by
  unfold phi
  linarith only [projection_gap θ k x y]

theorem phi_abs {θ k x j : ℝ} (hθ : θ ≤ 1) (hθ' : 0 ≤ θ)
    (hk : 0 ≤ k) (hx : 0 ≤ x) (hkj : k ≤ j) (hxj : x ≤ j) :
    |phi θ k x| ≤ (2*j + 1) * θ^2 := by
  have h := project_mem θ k x
  have h' : |project θ k x - k| ≤ 1 :=
    h.trans (by nlinarith only [hθ, hθ'])
  have hu : |x - k| ≤ j := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold phi
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num), abs_pow]
  have h1 := mul_le_mul h hu (abs_nonneg _) ((sq_nonneg θ))
  have h2 := mul_le_mul h h' (abs_nonneg _) (sq_nonneg θ)
  linarith only [h1, h2]

end Cerny.Sparse.Band
