module

public import Cerny.RecordsModelCoverCost

/-!
# Scalar estimates for the finite contradiction

X is a single growing power of n. The insertion tolerance is 1/X^20,
the number of training columns is about X^4 and the sample size is at
most 2Xt for t the dimension of the active space.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module Filter

universe u

variable {n d m J K M r t H : ℕ} {C α π X β : ℝ}

structure Margins (n d K r : ℕ) (C α π X : ℝ) : Prop where
  big : 512 ≤ X
  one : 1 ≤ C
  upper : C ≤ X
  dense : 1/X ≤ α
  freq : 1/X ≤ π
  cap : (K : ℝ) ≤ X
  rounds : (r : ℝ) ≤ X
  saved : (d : ℝ) * X^24 ≤ n
  room : X^24 ≤ n
  enough : (n:ℝ) < X^r

namespace Margins

variable (g : Margins n d K r C α π X)
include g

theorem xpos : 0 < X := by linarith only [g.big]

theorem xone : 1 ≤ X := by linarith only [g.big]

theorem npos : 0 < (n:ℝ) := (pow_pos g.xpos 24).trans_le g.room

theorem nbig : 4 ≤ n := by
  exact_mod_cast (show 4 ≤ (n:ℝ) from (by linarith only [g.big] : 4 ≤ X).trans
    ((le_self_pow₀ g.xone (by decide : 24 ≠ 0)).trans g.room))

theorem apos : 0 < α := (one_div_pos.mpr g.xpos).trans_le g.dense

theorem ppos : 0 < π := (one_div_pos.mpr g.xpos).trans_le g.freq

theorem grow {b : ℝ} {i j : ℕ} (hb : b ≤ 512) (hij : i < j) :
    b*X^i ≤ X^j :=
  calc
    _ ≤ X*X^i := mul_le_mul_of_nonneg_right (hb.trans g.big) (pow_nonneg g.xpos.le _)
    _ = X^(i+1) := (pow_succ' X i).symm
    _ ≤ _ := pow_le_pow_right₀ g.xone hij

theorem shift {b : ℝ} {i j : ℕ} (hb : b ≤ 512) (hij : i < j) :
    b/X^j ≤ 1/X^i := by
  have hx := g.xpos
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact g.grow hb hij

theorem dsmall : 8*(d:ℝ) ≤ α*n := by
  apply le_trans _ (mul_le_mul_of_nonneg_right g.dense (Nat.cast_nonneg _))
  rw [one_div,inv_mul_eq_div,le_div_iff₀ g.xpos]
  apply le_trans _ g.saved
  have hx := g.grow (by norm_num : (8:ℝ) ≤ 512) (by decide : 1 < 24)
  rw [pow_one] at hx
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg d)]

theorem csmall : 16*C*d ≤ n := by
  have hx := g.grow (by norm_num : (16:ℝ) ≤ 512) (by decide : 1 < 24)
  rw [pow_one] at hx
  calc
    _ = (d:ℝ)*(16*C) := by ring
    _ ≤ (d:ℝ)*X^24 := mul_le_mul_of_nonneg_left (by linarith only [hx,g.upper]) (Nat.cast_nonneg d)
    _ ≤ _ := g.saved

theorem ratio : (d:ℝ)/n ≤ 1/X^24 := by
  rw [div_le_div_iff₀ g.npos (pow_pos g.xpos _),one_mul]
  exact g.saved

theorem relative (hm : α*n ≤ m) : (d:ℝ)/m ≤ 1/X^23 := by
  have hm' := (mul_pos g.apos g.npos).trans_le hm
  rw [div_le_div_iff₀ hm' (pow_pos g.xpos _),one_mul]
  apply le_trans _ ((mul_le_mul_of_nonneg_right g.dense (Nat.cast_nonneg n)).trans hm)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ g.xpos,mul_assoc,← pow_succ]
  exact g.saved

theorem cap_cost (t : ℕ) :
    (3*C*t*d/n)/π ≤ (t:ℝ)/16 := by
  have hx := g.xpos
  have hc := one_pos.trans_le g.one
  calc
    _ = (3*C*t*((d:ℝ)/n))/π := by ring
    _ ≤ (3*X*t*(1/X^24))/(1/X) := by
      have hn := g.npos
      gcongr (_ * ?_ * _ * ?_) / ?_
      · exact g.upper
      · exact g.ratio
      · exact g.freq
    _ = (t:ℝ)*(3/X^22) := by field_simp
    _ ≤ _ := by
      have hl := g.grow (by norm_num : (48:ℝ) ≤ 512) (by decide : 0 < 22)
      rw [pow_zero,mul_one] at hl
      have hl' : 3/X^22 ≤ 1/16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hl]
      linarith only [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg t)]

end Margins

end Cerny.Model

