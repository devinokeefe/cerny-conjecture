module

public import Cerny.PulseList
public import Cerny.MarkerMetric
public import Cerny.CorrectionMask

/-!
# Marker amplification (8), (10). The logarithmic potential

Refine the current pattern by a random additional observation. Every
disagreement with an old classmate contributes the reciprocal of the
old class size to a lower bound on the mean decrease of the potential.
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse.Sequential

open Finset Real

variable {σ κ γ Ω : Type*} [DecidableEq κ] [DecidableEq γ]
    {Z : Finset σ} {x : σ}

def refineColor (f : σ → κ) (g : σ → γ) (x : σ) := (f x, g x)

def localCost (Z : Finset σ) (f : σ → κ) (d : σ → σ → ℝ) (x : σ) : ℝ :=
  (∑ y ∈ part Z f (f x), d x y) / (part Z f (f x)).card

theorem size_refine (hx : x ∈ Z) (f : σ → κ) (g : σ → γ) :
    log ((part Z (refineColor f g) (refineColor f g x)).card:ℝ) +
      localCost Z f (fun x y => flag (g x ≠ g y)) x ≤
    log ((part Z f (f x)).card:ℝ) := by
  let C := part Z f (f x)
  let T := part Z (refineColor f g) (refineColor f g x)
  have hi : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (part_positive hx _)
  have hj : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (part_positive hx _)
  have ht : T = C.filter (fun y => ¬ g x ≠ g y) := by
    ext y
    simp only [C,T,part,mem_filter,refineColor,Prod.mk.injEq,not_not,and_assoc,eq_comm]
  have he : (∑ y ∈ C, flag (g x ≠ g y)) + T.card = C.card := by
    rw [Sparse.flag_sum, ht, ← Nat.cast_add, card_filter_add_card_filter_not]
  have he' : (∑ y ∈ C, flag (g x ≠ g y)) / C.card + (T.card:ℝ) / C.card = 1 := by
    rw [← add_div, he, div_self hi.ne']
  have h := log_le_sub_one_of_pos (div_pos hj hi)
  rw [log_div hj.ne' hi.ne'] at h
  change log (T.card:ℝ) + (∑ y ∈ C, flag (g x ≠ g y)) / C.card ≤ log (C.card:ℝ)
  linarith only [h, he']

theorem volume_refine (Z : Finset σ) (f : σ → κ) (g : σ → γ) :
    volume Z (refineColor f g) +
      (∑ x ∈ Z, localCost Z f (fun x y => flag (g x ≠ g y)) x) ≤ volume Z f := by
  rw [volume, volume, ← sum_add_distrib]
  exact sum_le_sum fun _ hx => size_refine hx f g

variable [Fintype Ω]

theorem average_refine (Z : Finset σ) (f : σ → κ) (p : FiniteLaw Ω) (g : Ω → σ → γ) :
    p.mean (fun i => volume Z (refineColor f (g i))) +
      (∑ x ∈ Z, localCost Z f (fun x y => p.prob fun i => g i x ≠ g i y) x)
        ≤ volume Z f := by
  have h := p.mean_le (fun i => volume_refine Z f (g i))
  rw [p.mean_add, p.mean_sum Z
    (fun x i => localCost Z f (fun x y => flag (g i x ≠ g i y)) x)] at h
  simp only [localCost, div_eq_mul_inv, FiniteLaw.mean_mul, FiniteLaw.mean_sum] at h
  simpa only [localCost, div_eq_mul_inv, FiniteLaw.prob] using h

end Cerny.Pulse.Sequential
