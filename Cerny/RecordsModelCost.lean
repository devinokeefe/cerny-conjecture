module

public import Cerny.RecordsModelMargins

/-! # Failure and sample costs for the linear observation game -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module Filter

universe u

variable {n d m J K M r t H : ℕ} {C α π X β : ℝ}

namespace Margins

variable (g : Margins n d K r C α π X)
include g

theorem failure (hm : α*n ≤ m) :
    (1/X^20 + K*(3*(1/X^20)+3*d/m))/π ≤ 1/X^3 := by
  have hx := g.xpos
  have hd : 1/X^23 ≤ 1/X^20 := g.shift (by norm_num) (by decide)
  have hf := (g.relative hm).trans hd
  have he : 3*(d:ℝ)/m ≤ 3*(1/X^20) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hf (by norm_num)
  calc
    _ ≤ (1/X^20 + X*(3*(1/X^20)+3*(1/X^20)))/(1/X) := by
      gcongr (_ + ?_ * (_ + ?_)) / ?_
      · exact g.cap
      · exact g.freq
    _ = (1+6*X)/X^19 := by field_simp; ring
    _ ≤ (7*X)/X^19 := by
      gcongr
      linarith only [g.xone]
    _ = 7/X^18 := by field_simp
    _ ≤ 1/X^3 := g.shift (by norm_num) (by decide)

theorem sample_cost (hm : α*n ≤ m) (hM : (M:ℝ) ≤ 2*t*X) :
    M * ((1/X^20 + K*(3*(1/X^20)+3*d/m))/π + K*(1/X^3)) ≤ (t:ℝ)/16 := by
  have hx := g.xpos
  have hp := g.ppos
  have hf := g.failure hm
  calc
    _ ≤ 2*t*X * (1/X^3 + X*(1/X^3)) := by
      gcongr ?_ * (?_ + ?_ * _)
      · exact g.cap
    _ ≤ 2*t*X * (X*(1/X^3) + X*(1/X^3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (le_mul_of_one_le_left (by positivity) g.xone) le_rfl
    _ = (t:ℝ)*(4/X) := by field_simp; ring
    _ ≤ (t:ℝ)/16 := by
      have hl : 4/X ≤ 1/16 := by rw [div_le_div_iff₀ hx (by norm_num)]; linarith only [g.big]
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg t)]

theorem training_cost (hJ : X^4 ≤ (J:ℝ)+1) (hM : (M:ℝ) ≤ 2*t*X) :
    2*r*M/(J+1:ℝ) ≤ (t:ℝ)/16 := by
  have hx := g.xpos
  calc
    _ ≤ 2*X*(2*t*X)/X^4 := by
      gcongr (_ * ?_ * ?_) / ?_
      · exact g.rounds
    _ = (t:ℝ)*(4/X^2) := by field_simp; ring
    _ ≤ (t:ℝ)/16 := by
      have hl : 4/X^2 ≤ 1/16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [g.big,le_self_pow₀ g.xone (by decide : 2 ≠ 0)]
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg t)]

end Margins

end Cerny.Model

