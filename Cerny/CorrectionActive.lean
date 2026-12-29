module

public import Cerny.CorrectionPotential
public import Cerny.CorrectionAccount

/-!
# S2(11). Charging one increment to its active labels

Whenever either endpoint label stays in a single integer band, the
one-coordinate potentials absorb the entire mixed term. Otherwise the
remaining contribution is bounded by a sum of squares on the active set.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse.Band

open Finset

variable {σ : Type*} [Fintype σ]

open scoped Classical in
def active (j : ℕ) (θ : ℝ) (X Y : σ → ℝ) :=
  univ.filter (fun x => ¬ Small j θ (X x) (Y x))

def pair (j : ℕ) (θ x y : ℝ) :=
  x * y + F j θ x + F j θ y

open scoped Classical in
def cost (j : ℕ) (θ : ℝ) (X Y : σ → ℝ) (x y : σ) :=
  if x ∈ active j θ X Y ∧ y ∈ active j θ X Y
  then (Y x - X x)^2 + (Y y - X y)^2 else 0

variable {j : ℕ} {θ : ℝ}

theorem cost_nonneg (j : ℕ) (θ : ℝ) (X Y : σ → ℝ) (x y : σ) :
    0 ≤ cost j θ X Y x y := by
  unfold cost
  split <;> positivity

theorem cross (hθ : 0 < θ) (X Y : σ → ℝ) (x y : σ) :
    -(Y x - X x) * (Y y - X y) ≤
      energy j θ (X x) (Y x) + energy j θ (X y) (Y y) + cost j θ X Y x y := by
  classical
  by_cases hx : Small j θ (X x) (Y x)
  · exact (pair_small hθ hx (X y) (Y y)).trans
      (le_add_of_nonneg_right (cost_nonneg _ _ _ _ _ _))
  by_cases hy : Small j θ (X y) (Y y)
  · linarith only [pair_small hθ hy (X x) (Y x), cost_nonneg j θ X Y x y]
  have ha : x ∈ active j θ X Y ∧ y ∈ active j θ X Y :=
    ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
  rw [cost, ite_eq_left ha]
  linarith only [energy_nonneg j hθ (X x) (Y x), energy_nonneg j hθ (X y) (Y y),
    sq_nonneg (Y x - X x + (Y y - X y)), sq_nonneg (Y x - X x), sq_nonneg (Y y - X y)]

theorem step_pair (hθ : 0 < θ) (X Y : σ → ℝ) (x y : σ) :
    pair j θ (X x) (X y) ≤ pair j θ (Y x) (Y y) +
      (rate j θ (X x) - X y) * (Y x - X x) +
      (rate j θ (X y) - X x) * (Y y - X y) + cost j θ X Y x y := by
  have h := cross (j := j) hθ X Y x y
  unfold energy at h
  unfold pair
  linarith only [h]

theorem sum_cost (j : ℕ) (θ : ℝ) (X Y : σ → ℝ) :
    ∑ x, ∑ y, cost j θ X Y x y ≤
      2 * ((active j θ X Y).card : ℝ) * (∑ x, (Y x - X x)^2) := by
  classical
  let S := active j θ X Y
  let z := fun x => (Y x - X x)^2
  have hs : (∑ x, ∑ y, cost j θ X Y x y) = ∑ x ∈ S, ∑ y ∈ S, (z x + z y) := by
    calc
      _ = ∑ x ∈ S, ∑ y, cost j θ X Y x y := by
        symm
        apply sum_subset (subset_univ S)
        intro x _ hx
        exact sum_eq_zero fun _ _ => ite_eq_right fun h => hx h.1
      _ = ∑ x ∈ S, ∑ y ∈ S, cost j θ X Y x y := by
        apply sum_congr rfl
        intro x _
        symm
        apply sum_subset (subset_univ S)
        intro y _ hy
        exact ite_eq_right fun h => hy h.2
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        exact sum_congr rfl fun y hy => ite_eq_left ⟨hx, hy⟩
  rw [hs]
  have h : (∑ x ∈ S, z x) ≤ ∑ x, z x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _
  calc
    _ = 2 * (S.card : ℝ) * (∑ x ∈ S, z x) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end Cerny.Sparse.Band
