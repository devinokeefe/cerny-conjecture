module

public import Cerny.CaseAModelFinite
public import Cerny.PulseSetup

/-! # Numerical bounds for the fixed suffix in the interpolation argument -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Filter Real
variable {n t m d B L : ℕ} {ρ ζ α ξ : ℝ}

theorem prep_numbers (hn : 1 < (n:ℝ)) (hm : m ≤ n)
    (ha : 0 < α) (hm' : α*n ≤ m) (hρ : 0 ≤ ρ)
    (hξ : ξ ≤ 1/4) (hζ : 0 < ζ) (hz : 40*ζ ≤ ξ)
    (hd : d * (n:ℝ)^ξ ≤ m) (hr : ρ*(n:ℝ)^4 ≤ 1)
    (ht : 1 < 4*ζ*t)
    (h₁ : 3 ≤ (n:ℝ)^(ξ-6*ζ))
    (h₂ : 2 ≤ (n:ℝ)^(2*ζ)) (h₃ : 100*(t+1:ℝ)/α ≤ (n:ℝ)^(2*ζ)) :
    (100*(ρ + (d+1:ℝ)/m))^t*n < 1 ∧
    100*(t+1:ℝ)*(m*ρ + d + 1) ≤ m ∧
    m*ρ + d + 1 ≤ (powerBudget n (1-4*ζ) : ℝ) := by
  have hp := zero_lt_one.trans hn
  have hm₀ : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm'
  have hm₁ : (m:ℝ) ≤ n := Nat.cast_le.mpr hm
  have hmr : (m:ℝ)*ρ ≤ 1 := by
    have hh := hm₁.trans (le_self_pow₀ hn.le (by decide : (4:ℕ) ≠ 0))
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hh hρ).trans hr
  have hd' : (d:ℝ) ≤ (n:ℝ)^(1-ξ) := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hp ξ)
    rw [← rpow_add hp,sub_add_cancel,rpow_one]
    exact hd.trans hm₁
  let E := (m:ℝ)*ρ + d + 1
  have he : E ≤ (n:ℝ)^(1-6*ζ) := calc
    _ ≤ 3*(n:ℝ)^(1-ξ) := by
      have hu := one_le_rpow hn.le (show 0 ≤ 1-ξ by linarith only [hξ])
      unfold E
      linarith only [hu,hd',hmr]
    _ ≤ (n:ℝ)^(ξ-6*ζ)*(n:ℝ)^(1-ξ) := by gcongr
    _ = _ := by rw [← rpow_add hp,show ξ-6*ζ+(1-ξ) = 1-6*ζ by ring]
  have he₀ : 0 ≤ E := by unfold E; positivity
  have hs : 100*(t+1:ℝ)*E ≤ m*(n:ℝ)^(-4*ζ) := calc
    _ ≤ ((n:ℝ)^(2*ζ)*α)*(n:ℝ)^(1-6*ζ) :=
      mul_le_mul ((div_le_iff₀ ha).mp h₃) he he₀ (by positivity)
    _ = (α*n)*(n:ℝ)^(-4*ζ) := by
      rw [mul_comm _ α,mul_assoc,← rpow_add hp,show 2*ζ+(1-6*ζ) = 1 + -4*ζ by ring,
        rpow_add hp,rpow_one,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm' (by positivity)
  refine ⟨?_,hs.trans (mul_le_of_le_one_right (by positivity)
    (rpow_le_one_of_one_le_of_nonpos hn.le (by linarith only [hζ]))),?_⟩
  · have h : 100*(ρ + (d+1:ℝ)/m) ≤ (n:ℝ)^(-4*ζ) := by
      apply le_of_mul_le_mul_left _ hm₀
      calc
        _ = 100*E := by unfold E; field_simp; ring
        _ ≤ 100*(t+1:ℝ)*E := by
          have ht' : (1:ℝ) ≤ (t+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) ht') he₀
        _ ≤ _ := hs
    calc
      _ ≤ ((n:ℝ)^(-4*ζ))^t*n := by gcongr
      _ = (n:ℝ)^((-4*ζ)*t+1) := by rw [← rpow_mul_natCast hp.le,rpow_add_one hp.ne']
      _ < 1 := by
        refine lt_of_lt_of_eq ?_ (rpow_zero (n:ℝ))
        exact rpow_lt_rpow_of_exponent_lt hn (by linarith only [ht])
  · have h₄ : 1 ≤ (n:ℝ)^(1-6*ζ) := one_le_rpow hn.le (by linarith only [hξ,hz])
    have h₅ : 2*(n:ℝ)^(1-6*ζ) ≤ (n:ℝ)^(1-4*ζ) :=
      (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (n:ℝ)^(1-6*ζ))).trans_eq
        (by rw [← rpow_add hp, show 2*ζ+(1-6*ζ) = 1-4*ζ by ring])
    have h₆ : (n:ℝ)^(1-4*ζ) < (powerBudget n (1-4*ζ):ℝ)+1 := Nat.lt_floor_add_one _
    change E ≤ _
    linarith only [he,h₄,h₅,h₆]

theorem prep_length (hn : 1 ≤ (n:ℝ)) (hζ : 0 < ζ) (hz : 40*ζ ≤ ξ)
    (ha : L ≤ powerBudget n (2-20*ξ))
    (hb : (B:ℝ) ≤ (n:ℝ)^(2-10*ξ)) (ht : (t:ℝ)+1 ≤ (n:ℝ)^(10*ξ-10*ζ)) :
    L + t*B ≤ powerBudget n (2-10*ζ) := by
  have hp := zero_lt_one.trans_le hn
  have hl := ((Nat.cast_le.mpr ha).trans (powerBudget_le _)).trans
    (rpow_le_rpow_of_exponent_le hn (show 2-20*ξ ≤ 2-10*ξ by linarith only [hζ,hz]))
  apply Nat.le_floor
  rw [Nat.cast_add, Nat.cast_mul]
  calc
    _ ≤ (n:ℝ)^(2-10*ξ) + t*(n:ℝ)^(2-10*ξ) := by gcongr
    _ = ((t:ℝ)+1)*(n:ℝ)^(2-10*ξ) := by ring
    _ ≤ (n:ℝ)^(10*ξ-10*ζ)*(n:ℝ)^(2-10*ξ) := by gcongr
    _ = _ := by rw [← rpow_add hp,show 10*ξ-10*ζ+(2-10*ξ) = 2-10*ζ by ring]

end Cerny.Model
