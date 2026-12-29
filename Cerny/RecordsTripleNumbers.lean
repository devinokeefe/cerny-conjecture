module

public import Cerny.RecordsTripleData
public import Cerny.RecordsMarkRoom
public import Cerny.RecordsWeightMargin

/-! # Ratio three. Price slack and sparse arrivals. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Stat Diffuse Rowan

universe u

variable {n K B L : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z U : Finset (Fin n)} {G F : Draw ι} {e d r M E : ℝ}
    {b h D w : List ι} {ρ ρ' : Fin n → ℝ}

open Real

variable {a f γ δ t ℓ θ z α ε η : ℝ} {D₀ m H : ℕ}

theorem route_cost (hn : 0 < (n:ℝ)) (h : (m:ℝ)+1 ≤ (n:ℝ)^(a-f)) :
    (m+1) * powerBudget n f ≤ powerBudget n a := by
  apply Nat.le_floor
  push_cast
  exact (mul_le_mul_of_nonneg_left (powerBudget_le f) (by positivity)).trans
    (Marker.rpow_factor hn h)

theorem sparse_cost (hn : 0 < (n:ℝ)) (hd : 0 ≤ d)
    (h : 402*d ≤ (n:ℝ)^(δ-2*γ)) :
    402 * (powerBudget n (1-δ):ℝ) * d ≤ ((n:ℝ)^(-γ))^2 * n := by
  rw [mul_right_comm, ← rpow_mul_natCast hn.le, Nat.cast_ofNat, ← rpow_add_one hn.ne']
  apply (mul_le_mul_of_nonneg_left (powerBudget_le _) (by positivity : 0 ≤ 402*d)).trans
  apply Marker.rpow_factor hn
  rw [show -γ*2+1-(1-δ)=δ-2*γ by ring]
  exact h

theorem noise (hn : 1 ≤ (n:ℝ)) : (n:ℝ)*(n:ℝ)^(-12:ℝ) ≤ 1 := by
  rw [mul_comm,← rpow_add_one (zero_lt_one.trans_le hn).ne']
  exact rpow_le_one_of_one_le_of_nonpos hn (by norm_num)

theorem fresh_cost (hn : 1 ≤ (n:ℝ)) (ha : 0 < α) (hr : α*n ≤ r) :
    (n:ℝ)^(-12:ℝ) + 2/r ≤ (1+2/α)/n := by
  have hp := zero_lt_one.trans_le hn
  rw [add_div]
  refine add_le_add ((le_div_iff₀' hp).mpr (noise hn)) ?_
  rw [show 2 / α / (n:ℝ) = 2 / (α*(n:ℝ)) by ring]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hr

theorem test_cost (hn : 1 ≤ (n:ℝ)) (ht : 2 < t) (hℓ : ℓ < 3)
    (hz : 12 ≤ (n:ℝ)^(ℓ-t-z))
    (h₁ : (B:ℝ) ≤ (n:ℝ)^t) (h₂ : (H:ℝ) ≤ (n:ℝ)^t)
    (hw : (w.length:ℝ) ≤ (n:ℝ)^t) :
    2 * ((n:ℝ)^(1-ℓ) * ((↑(2*powerBudget n t + B):ℝ) + w.length + H) +
      n * (n:ℝ)^(-12:ℝ)) ≤ (n:ℝ)^(1-z) := by
  have h₃ : (↑(2*powerBudget n t + B):ℝ) + w.length + H ≤ 5*(n:ℝ)^t := by
    push_cast
    linarith only [h₁,h₂,hw,powerBudget_le (n:=n) t]
  have hp := zero_lt_one.trans_le hn
  have h₄ := mul_le_mul_of_nonneg_left h₃ (rpow_nonneg hp.le (1-ℓ))
  rw [mul_left_comm _ 5,← rpow_add hp] at h₄
  have h₅ := one_le_rpow hn (show 0 ≤ 1-ℓ+t by linarith only [ht,hℓ])
  apply le_trans _ (Marker.rpow_factor (a:=1-ℓ+t) (M:=12) hp
    (by rw [show 1-z-(1-ℓ+t) = ℓ-t-z by ring]; exact hz))
  linarith only [h₄,h₅,noise hn]

theorem omission (hn : 1 ≤ (n:ℝ)) (hε : 0 < ε) (hroom : 117/ε ≤ (n:ℝ)^η)
    (hd : η ≤ δ) (hz : η ≤ z) (hη : η ≤ ℓ-(3-θ))
    (hD : (D.length:ℝ) ≤ (n:ℝ)^(3-θ)) :
    35 * (2*(powerBudget n (1-δ):ℝ) + (n:ℝ)^(1-z)) +
      6*((n:ℝ)^(1-ℓ)*D.length) + 6 * powerBudget n (1-δ) ≤ ε*n := by
  have h₁ := (powerBudget_le (n:=n) (1-δ)).trans
    (rpow_le_rpow_of_exponent_le hn (sub_le_sub_left hd 1))
  have h₂ := rpow_le_rpow_of_exponent_le hn (sub_le_sub_left hz 1)
  have hp := zero_lt_one.trans_le hn
  have h₃ := mul_le_mul_of_nonneg_left hD (rpow_nonneg hp.le (1-ℓ))
  rw [← rpow_add hp] at h₃
  have h₄ := rpow_le_rpow_of_exponent_le hn
    (show 1-ℓ+(3-θ) ≤ 1-η by linarith only [hη])
  linarith only [h₁,h₂,h₃,h₄,Marker.rpow_pay hp hε hroom]

end Cerny.Triple

