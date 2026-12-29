module

public import Cerny.MarkerPowers

/-! # G. Radii, sizes of balls and the bound on small cells -/

@[expose] public section
noncomputable section
namespace Cerny.Marker.Margins

open Finset Real

variable {n k : ℕ} {s a g δ β ξ τ : ℝ} (m : Margins n k s a g δ β ξ τ)
include m

theorem linear_bound (hβ : 0 < β) : (n:ℝ)^(g+2*τ) ≤ β*n := by
  have hp := m.npos
  calc
    _ ≤ ((n:ℝ)^τ * β) * (n:ℝ)^(g+2*τ) := le_mul_of_one_le_left (by positivity) m.cap
    _ = β * ((n:ℝ)^τ * (n:ℝ)^(g+2*τ)) := by ring
    _ ≤ _ := by
      have hb := hβ.le
      rw [← rpow_add hp]
      apply mul_le_mul_of_nonneg_left _ hb
      exact (rpow_le_rpow_of_exponent_le m.room.le (by linarith only [m.linear] :
        τ + (g+2*τ) ≤ 1)).trans_eq (rpow_one _)

theorem steps : (n:ℝ)^(a-5*τ) ≤ (powerBudget n (a-4*τ):ℝ) := by
  have hp := m.npos
  have hn := one_le_rpow m.room.le (sub_nonneg.mpr m.error)
  have hh := mul_le_mul_of_nonneg_right m.large (show 0 ≤ (n:ℝ)^(a-5*τ) by positivity)
  rw [← rpow_add hp, show τ + (a-5*τ) = a-4*τ by ring] at hh
  unfold powerBudget
  linarith only [hh,hn,Nat.lt_floor_add_one ((n:ℝ)^(a-4*τ))]

theorem ball_size {V : Finset (Fin n)} (hv : (n:ℝ)^(s-τ) ≤ V.card) :
    (n:ℝ)^(g+2*τ) ≤ ((powerBudget n (a-4*τ)*V.card : ℕ):ℝ) := by
  have hp := m.npos
  rw [Nat.cast_mul]
  refine le_trans (b := (n:ℝ)^(a-5*τ) * (n:ℝ)^(s-τ)) ?_
    (mul_le_mul m.steps hv (by positivity) (by positivity))
  rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le m.room.le (by linarith only [m.volume])

theorem radius :
    (powerBudget n (a-4*τ):ℝ) * (2 * (2*(n:ℝ)^(-a+τ))) ≤ (n:ℝ)^(-2*τ) := by
  have hp := m.npos
  have hle : (powerBudget n (a-4*τ):ℝ) ≤ (n:ℝ)^(a-4*τ) := Nat.floor_le (by positivity)
  calc
    _ ≤ (n:ℝ)^(a-4*τ) * (2 * (2*(n:ℝ)^(-a+τ))) := by gcongr
    _ = 4*((n:ℝ)^(a-4*τ) * (n:ℝ)^(-a+τ)) := by ring
    _ ≤ (n:ℝ)^τ * ((n:ℝ)^(a-4*τ) * (n:ℝ)^(-a+τ)) :=
      mul_le_mul_of_nonneg_right m.large (by positivity)
    _ = _ := by rw [← rpow_add hp, ← rpow_add hp, show τ+(a-4*τ+(-a+τ)) = -2*τ by ring]

theorem finish {N : ℝ}
    (h : (n:ℝ)^(g+2*τ) * (N - (n:ℝ)^(1-ξ) - n*(n:ℝ)^(-2*τ)) ≤
      n*(powerBudget n g:ℝ)) : N ≤ (n:ℝ)^(1-τ) := by
  have hp := m.npos
  have hl : (n:ℝ)^(1-ξ) ≤ (n:ℝ)^(1-2*τ) :=
    rpow_le_rpow_of_exponent_le m.room.le (by linarith only [m.losses])
  have hm : (n:ℝ) * (n:ℝ)^(-2*τ) = (n:ℝ)^(1-2*τ) := by
    rw [show 1-2*τ = 1 + -2*τ by ring, rpow_add hp, rpow_one]
  have hh : N - (n:ℝ)^(1-ξ) - n*(n:ℝ)^(-2*τ) ≤ (n:ℝ)^(1-2*τ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^(g+2*τ) by positivity)
    refine h.trans ?_
    rw [← rpow_add hp, show g+2*τ+(1-2*τ) = 1+g by ring, rpow_add hp, rpow_one]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hp.le
  have hroom := mul_le_mul_of_nonneg_right m.large
    (show 0 ≤ (n:ℝ)^(1-2*τ) by positivity)
  rw [← rpow_add hp, show τ+(1-2*τ) = 1-τ by ring] at hroom
  linarith only [hroom, hh, hl, hm, show 0 ≤ (n:ℝ)^(1-2*τ) by positivity]

end Cerny.Marker.Margins
