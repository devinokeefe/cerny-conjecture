module

public import Cerny.CorrectionProjection
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# S2(10). The compensated one-coordinate potential

Apart from a decreasing linear term the potential is uniformly small.
Its convexity pays a fixed fraction of every squared increment and a
large multiple of squared increments within any integer band.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse.Band

open Finset

def F (j : ℕ) (θ x : ℝ) :=
  θ * x^2 + (∑ k ∈ range (j+1), phi θ k x) / θ - 6 * (j+1 : ℝ) * x

/-- Negative of the slope of F. -/
def rate (j : ℕ) (θ x : ℝ) :=
  6 * (j+1 : ℝ) - 2 * θ * x - (∑ k ∈ range (j+1), 2 * (project θ k x - k)) / θ

def energy (j : ℕ) (θ x y : ℝ) :=
  F j θ y - F j θ x + rate j θ x * (y - x)

def Small (j : ℕ) (θ x y : ℝ) :=
  ∃ k : ℕ, k ≤ j ∧ |x - k| ≤ θ^2 ∧ |y - k| ≤ θ^2

variable {j : ℕ} {θ x y : ℝ}

theorem energy_bound (j : ℕ) (hθ : 0 < θ) (x y : ℝ) :
    θ * (y - x)^2 + (∑ k ∈ range (j+1), (project θ k y - project θ k x)^2) / θ ≤
      energy j θ x y := by
  have h := sum_le_sum (s := range (j+1)) fun k _ => phi_gap θ k x y
  simp only [sum_sub_distrib, ← sum_mul] at h
  apply (add_le_add le_rfl (div_le_div_of_nonneg_right h hθ.le)).trans
  unfold energy rate F
  exact le_of_eq (by ring)

theorem energy_ge (j : ℕ) (hθ : 0 < θ) (x y : ℝ) :
    θ * (y - x)^2 ≤ energy j θ x y :=
  (le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hθ.le)).trans
    (energy_bound j hθ x y)

theorem energy_nonneg (j : ℕ) (hθ : 0 < θ) (x y : ℝ) :
    0 ≤ energy j θ x y :=
  (mul_nonneg hθ.le (sq_nonneg _)).trans (energy_ge j hθ x y)

theorem energy_small (hθ : 0 < θ) (h : Small j θ x y) :
    (y - x)^2 ≤ θ * energy j θ x y := by
  obtain ⟨k, hk, hx, hy⟩ := h
  have hs := single_le_sum (f := fun k : ℕ => (project θ k y - project θ k x)^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [project_fixed θ k x hx, project_fixed θ k y hy] at hs
  rw [mul_comm, ← div_le_iff₀ hθ]
  exact (div_le_div_of_nonneg_right hs hθ.le).trans ((le_add_of_nonneg_left
    (mul_nonneg hθ.le (sq_nonneg _))).trans (energy_bound j hθ x y))

theorem pair_small (hθ : 0 < θ) (h : Small j θ x y) (u v : ℝ) :
    -(y - x) * (v - u) ≤ energy j θ x y + energy j θ u v := by
  have h₂ := mul_le_mul_of_nonneg_left (energy_ge j hθ u v) hθ.le
  apply le_of_mul_le_mul_left _ hθ
  linarith only [h₂, energy_small hθ h, sq_nonneg (y - x + θ * (v - u)),
    sq_nonneg (y - x), sq_nonneg (θ * (v - u))]

theorem rate_bounds (hθ : 0 < θ) (hθ' : θ ≤ 1) (hx : 0 ≤ x) (hxj : x ≤ j) :
    (j : ℝ) ≤ rate j θ x ∧ rate j θ x ≤ 8 * (j + 1 : ℝ) := by
  have hs : |(∑ k ∈ range (j+1), 2 * (project θ k x - k)) / θ| ≤
      2 * (j+1 : ℝ) := by
    rw [abs_div, abs_of_pos hθ, div_le_iff₀ hθ]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range (j+1), 2 * θ := by
        apply sum_le_sum
        intro k _
        rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
        exact mul_le_mul_of_nonneg_left ((project_mem θ k x).trans
          (by nlinarith)) (by norm_num)
      _ = _ := by simp; ring
  unfold rate
  obtain ⟨hu, hv⟩ := abs_le.mp hs
  constructor <;> nlinarith

theorem F_linear (hθ : 0 < θ) (hθ' : θ ≤ 1) (hx : 0 ≤ x) (hxj : x ≤ j) :
    |F j θ x + 6 * (j+1 : ℝ) * x| ≤ 4 * (j+1 : ℝ)^2 * θ := by
  have hs : |(∑ k ∈ range (j+1), phi θ k x) / θ| ≤
      (j+1 : ℝ) * (2*j + 1) * θ := by
    rw [abs_div, abs_of_pos hθ, div_le_iff₀ hθ]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k ∈ range (j+1), (2*(j : ℝ) + 1) * θ^2 := by
        apply sum_le_sum
        intro k hk
        have hk' : (k : ℝ) ≤ j := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hk))
        exact phi_abs hθ' hθ.le (Nat.cast_nonneg k) hx hk' hxj
      _ = _ := by simp; ring
  unfold F
  rw [sub_add_cancel]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg hθ.le (sq_nonneg x))]
  have hx' : θ * x^2 ≤ θ * (j : ℝ)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxj 2) hθ.le
  linarith only [hx', hs, hθ, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hθ.le,
    mul_nonneg (sq_nonneg (j : ℝ)) hθ.le]

end Cerny.Sparse.Band
