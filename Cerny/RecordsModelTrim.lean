module

public import Cerny.RecordsModelMargins

/-! # Margins for losses under successive changes of chart -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module Filter

universe u

variable {n d m J K M r t H : ℕ} {C α π X β : ℝ}

namespace Margins

variable (g : Margins n d K r C α π X)
include g

theorem columns : ∃ J : ℕ, X^4 ≤ (J:ℝ)+1 ∧ (J:ℝ)+2 ≤ 2*X^4 := by
  have hx := g.xpos
  have hx' := le_self_pow₀ g.xone (by decide : 4 ≠ 0)
  exact ⟨⌊X^4⌋₊, (Nat.lt_floor_add_one _).le,
    by linarith only [hx',g.big,Nat.floor_le (show 0 ≤ X^4 by positivity)]⟩

theorem changes (hJ : (J:ℝ)+2 ≤ 2*X^4) :
    (2*((J:ℝ)+1)+(J+2:ℝ)*(2*((J:ℝ)+1)+1))*d ≤ (1/X^10)*n := by
  have hx := g.xpos
  have hj : (J:ℝ)+1 ≤ 2*X^4 := by linarith only [hJ]
  have hj' : 2*((J:ℝ)+1)+1 ≤ 5*X^4 := by
    linarith only [hJ,one_le_pow₀ g.xone (n:=4)]
  have he : 2*((J:ℝ)+1)+(J+2:ℝ)*(2*((J:ℝ)+1)+1) ≤ X^14 := by
    calc
      _ ≤ 2*(2*X^4)+(2*X^4)*(5*X^4) := by
        gcongr _ * ?_ + ?_ * ?_
      _ ≤ 14*X^8 := by linarith only [pow_le_pow_right₀ g.xone (by decide : 4 ≤ 8)]
      _ ≤ _ := g.grow (by norm_num) (by decide)
  apply le_trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg d))
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  apply le_trans _ g.saved
  exact le_of_eq (by ring)

theorem tolerance (hJ : (J:ℝ)+2 ≤ 2*X^4) :
    4/α*(4*(1/X^10)/α+((J:ℝ)+1)*(1/X^20)) + 1/n ≤ 1/X^6 := by
  have hx := g.xpos
  have hn := g.npos
  have ha : 4/α ≤ 4*X := by
    rw [div_le_iff₀ g.apos]
    have hh := (div_le_iff₀ hx).mp g.dense
    linarith only [hh]
  have hb : 4*(1/X^10)/α ≤ 4/X^9 := by
    calc
      _ ≤ 4*(1/X^10)/(1/X) := div_le_div_of_nonneg_left (by positivity) (by positivity) g.dense
      _ = _ := by field_simp
  have hc : ((J:ℝ)+1)*(1/X^20) ≤ 2/X^9 := by
    have hj : (J:ℝ)+1 ≤ 2*X^4 := by linarith only [hJ]
    calc
      _ ≤ (2*X^4)*(1/X^20) := mul_le_mul_of_nonneg_right hj (by positivity)
      _ = 2/X^16 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ g.xone (by decide))
  have he : 1/(n:ℝ) ≤ 1/X^8 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
    ((pow_le_pow_right₀ g.xone (by decide : 8 ≤ 24)).trans g.room)
  calc
    _ ≤ 4*X*(4/X^9+2/X^9)+1/X^8 := add_le_add
      (mul_le_mul ha (add_le_add hb hc) (by have := g.apos; positivity) (by positivity)) he
    _ = 25/X^8 := by field_simp; ring
    _ ≤ _ := g.shift (by norm_num) (by decide)

theorem residual :
    1 / X^3 < 1 ∧ (3*(1 / X^6)/(1 / X^3))^r * (n:ℝ) < 1 := by
  have hx := g.xpos
  constructor
  · exact (div_lt_one (by positivity)).mpr
      ((by linarith only [g.big] : 1 < X).trans_le (le_self_pow₀ g.xone (by decide)))
  have hl : 3*(1/X^6)/(1/X^3) ≤ 1/X := by
    rw [show 3*(1/X^6)/(1/X^3) = 3/X^3 by field_simp]
    simpa using g.shift (by norm_num : (3:ℝ) ≤ 512) (by decide : 1 < 3)
  calc
    _ ≤ (1/X)^r * (n:ℝ) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hl r) (Nat.cast_nonneg _)
    _ < 1 := by rw [div_pow,one_pow,one_div,inv_mul_eq_div]; exact (div_lt_one (by positivity)).mpr g.enough

end Margins

end Cerny.Model

