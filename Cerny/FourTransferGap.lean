module

public import Cerny.FourTransferScale

/-! # Coupling (71). Strict scalar gap for the stopped product -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan
open scoped Classical

universe u

variable {n B d t h T C k L r : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {a b v w : List ι} {α ρ D E F : ℝ} {G : Draw ι}
    {Y U X Z : Finset (Fin n)}

open Real

theorem scalar_gap {k C r n D F Q : ℝ}
    (hk : 0 < k) (hC : 0 < C) (hn : 0 ≤ n) (hF : 0 < F)
    (hd : D ≤ F) (hq : Q ≤ 4*D)
    (he : n*C*D ≤ 2*k*F)
    (hr : 200*F ≤ α*r)
    (hb : n/C ≤ 2*F) :
    8*n*C*(Q+2*D)+k*(2*Q+2*D+n/C) < k*(α*r-Q-2*F) := by
  have ha := mul_le_mul_of_nonneg_left hq (show 0 ≤ n*C by positivity)
  have ht : 2*Q+2*D+n/C+Q+2*F ≤ 18*F := by linarith only [hd,hq,hb]
  linarith only [ha,he,mul_le_mul_of_nonneg_left ht hk.le,
    mul_le_mul_of_nonneg_left hr hk.le,mul_pos hk hF]

theorem floor_half {p : ℝ} (h : 2 ≤ (n:ℝ)^p) :
    (n:ℝ)^p ≤ 2*powerBudget n p := by
  have ht : (n:ℝ)^p < (powerBudget n p:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [h,ht]

variable {ζ : ℝ}

theorem fee_power (hn : 1 ≤ (n:ℝ)) (hu : 100*ζ ≤ 1)
    (hd : (d:ℝ) ≤ (n:ℝ)^(1-40*ζ)) (hρ : ρ*n ≤ 1) :
    transferFee n d ρ ((n:ℝ)^(1-40*ζ)) ≤ 4*(n:ℝ)^(1-40*ζ) := by
  unfold transferFee
  have h := one_le_rpow hn (show 0 ≤ 1-40*ζ by linarith only [hu])
  linarith only [hd,hρ,h]

theorem gap_power (hn : 1 ≤ (n:ℝ)) (hζ : 0 < ζ) (ha : 0 < α)
    (hh : 400/α ≤ (n:ℝ)^(2*ζ))
    (hk : (n:ℝ)^(1-7*ζ) ≤ 2*k)
    (hc : (n:ℝ)^(4*ζ) ≤ 2*C) (hc' : (C:ℝ) ≤ (n:ℝ)^(4*ζ))
    (hr : (n:ℝ)^(1-2*ζ) ≤ 2*r)
    (hQ : E ≤ 4*(n:ℝ)^(1-40*ζ)) :
    let x := (n:ℝ)
    8*x*C*(E+2*x^(1-40*ζ))+k*(2*E+2*x^(1-40*ζ)+x/(C:ℝ)) <
      k*(α*r-E-2*x^(1-4*ζ)) := by
  have hp := zero_lt_one.trans_le hn
  have hk' : 0 < (k:ℝ) := by
    linarith only [hk,rpow_pos_of_pos hp (1-7*ζ)]
  have hc₀ : 0 < (C:ℝ) := by
    linarith only [hc,rpow_pos_of_pos hp (4*ζ)]
  apply scalar_gap hk' hc₀ hp.le (by positivity)
    (rpow_le_rpow_of_exponent_le hn (by linarith only [hζ])) hQ
  · refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc' hp.le) (by positivity)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (by positivity))
    rw [mul_assoc,← rpow_add hp,← rpow_add hp]
    exact (show (n:ℝ)*(n:ℝ)^(4*ζ+(1-40*ζ)) = (n:ℝ)^(1+(4*ζ+(1-40*ζ))) by
      rw [rpow_add hp (1:ℝ),rpow_one]).trans_le (rpow_le_rpow_of_exponent_le hn
        (by linarith only [hζ]))
  · have hh' := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hh)
      (show 0 ≤ (n:ℝ)^(1-4*ζ) by positivity)
    rw [mul_comm _ α,mul_assoc,← rpow_add hp,show 2*ζ+(1-4*ζ)=1-2*ζ by ring] at hh'
    linarith only [hh',mul_le_mul_of_nonneg_left hr ha.le]
  · rw [div_le_iff₀ hc₀]
    have he := mul_le_mul_of_nonneg_left hc (show 0 ≤ (n:ℝ)^(1-4*ζ) by positivity)
    rw [← rpow_add hp,show 1-4*ζ+4*ζ=1 by ring,rpow_one] at he
    linarith only [he]

end Cerny.Four
