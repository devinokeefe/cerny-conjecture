module

public import Cerny.PhaseStatGame

/-!
# S2. Mean origin rows

Each draw of a set counts its elements once. Taking the mean of
these counting rows and only then normalizing handles random sets
of variable cardinality. Even the empty set contributes correctly.
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat

open Finset

variable {Ω σ : Type*} [Fintype Ω] [Fintype σ] [DecidableEq σ]
    (d : FiniteLaw Ω) (X : Ω → Finset σ)

def mass : ℝ := d.mean fun i => (X i).card

def occupancy (y : σ) : ℝ := d.prob fun i => y ∈ X i

theorem occupancy_sum : ∑ y, occupancy d X y = mass d X := by
  unfold occupancy FiniteLaw.prob mass
  rw [← d.mean_sum univ (fun y i => flag (y ∈ X i))]
  congr 1
  funext i
  have he : (∑ y : σ, flag (y ∈ X i)) = ∑ y : σ, if y ∈ X i then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro y _
    by_cases hy : y ∈ X i <;> simp [hy, flag]
  rw [he, ← sum_filter]
  simp

omit [Fintype σ] [DecidableEq σ] in
theorem occupancy_nonneg (y : σ) : 0 ≤ occupancy d X y :=
  d.mean_nonneg (fun _ => flag_nonneg _)

omit [Fintype σ] [DecidableEq σ] in
theorem mass_nonneg : 0 ≤ mass d X := d.mean_nonneg (fun _ => Nat.cast_nonneg _)

theorem origin_weights (x : σ) :
    ∃ a : FiniteLaw σ, ∀ y : σ, mass d X * a.wt y = occupancy d X y := by
  by_cases h : mass d X = 0
  · refine ⟨FiniteLaw.point x, fun y => ?_⟩
    rw [h, zero_mul]
    have hu : occupancy d X y ≤ ∑ z, occupancy d X z :=
      single_le_sum (f := occupancy d X) (fun z _ => occupancy_nonneg d X z) (mem_univ _)
    exact le_antisymm (occupancy_nonneg d X y) (hu.trans_eq ((occupancy_sum d X).trans h))
  · let a : FiniteLaw σ := {
      wt := fun y => occupancy d X y / mass d X
      nonneg := fun y => div_nonneg (occupancy_nonneg d X y) (mass_nonneg d X)
      sum_eq_one := by simp only [div_eq_mul_inv, ← sum_mul, occupancy_sum, mul_inv_cancel₀ h]
    }
    exact ⟨a, fun y => mul_div_cancel₀ _ h⟩

/-- S2.1. The normalized unconditional counting row. The value in the
zero-mass case is immaterial once multiplied by the original mass. -/
theorem origin_row (x : σ) :
    ∃ a : FiniteLaw σ, ∀ f : σ → ℝ, mass d X * a.mean f =
      d.mean (fun i => ∑ y ∈ X i, f y) := by
  obtain ⟨a, ha⟩ := origin_weights d X x
  refine ⟨a, fun f => ?_⟩
  rw [FiniteLaw.mean, mul_sum]
  simp only [← mul_assoc, ha]
  calc
    _ = d.mean (fun i => ∑ y, flag (y ∈ X i) * f y) := by
      rw [d.mean_sum univ (fun y i => flag (y ∈ X i) * f y)]
      simp only [d.mean_mul, occupancy, FiniteLaw.prob]
    _ = _ := by
      congr 1
      funext i
      have hs : (∑ y : σ, flag (y ∈ X i) * f y) =
          ∑ y : σ, if y ∈ X i then f y else 0 := by
        apply sum_congr rfl
        intro y _
        by_cases hy : y ∈ X i <;> simp [hy, flag]
      rw [hs, ← sum_filter]
      simp

end Cerny.Stat
