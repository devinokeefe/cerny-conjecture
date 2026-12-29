module

public import Cerny.RecordsMarkStages

/-! # G. Expenses of one increase of the pattern size. -/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Stat Short

universe u v

variable {n i B T : ℕ} {ι : Type u} {σ : Type v} {A : DFA ι (Fin n)}
    {Y : Finset (Fin n)} {L R : Draw ι} {b : List ι} {ε : ℝ}


open Real Filter

variable {a r s t z z' ξ α μ : ℝ}

theorem rpow_pay {N α x : ℝ} (hn : 0 < N) (hα : 0 < α)
    (h : x / α ≤ N^a) : x * N^(1-a) ≤ α*N := by
  rw [div_le_iff₀ hα] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ N^(1-a))).trans_eq ?_
  rw [mul_right_comm, ← rpow_add hn, show a+(1-a)=1 by ring,rpow_one,mul_comm]

theorem measure_room {D m : ℕ} (hn : 1 ≤ (n:ℝ)) (hα : 0 < α)
    (hm : α * n ≤ m) (hr : 0 < r) (hra : r < 2*a)
    (hd : (D:ℝ) ≤ (n:ℝ)^(1-4*a))
    (h₁ : 64 / α ≤ (n:ℝ)^μ) (h₂ : 128 / α ≤ (n:ℝ)^a) :
    16 * ((n:ℝ)^(1-μ) + 2 * ((powerBudget n r:ℝ)+1) * D + α/64*n) ≤ m := by
  have hp := zero_lt_one.trans_le hn
  have he := rpow_pay hp hα h₁
  have hs := rpow_pay hp hα h₂
  have hj := powerBudget_le (n:=n) r
  have hJ : (powerBudget n r:ℝ) + 1 ≤ 2 * (n:ℝ)^r := by
    linarith only [hj,one_le_rpow hn hr.le]
  have hL := mul_le_mul hJ hd (Nat.cast_nonneg _) (by positivity)
  rw [mul_assoc,← rpow_add hp] at hL
  have hu : (n:ℝ)^(r+(1-4*a)) ≤ (n:ℝ)^(1-a) :=
    rpow_le_rpow_of_exponent_le hn (by linarith only [hra,hr])
  linarith only [hm,hs,he,hL,hu]

theorem room_lists (hn : 1 ≤ (n:ℝ)) (hr : 0 < r) (hz : 2 ≤ (n:ℝ)^(z-(r+z'))) :
    (powerBudget n r + 1) * powerBudget n z' ≤ powerBudget n z := by
  have hp := zero_lt_one.trans_le hn
  have hj : (powerBudget n r:ℝ) + 1 ≤ 2 * (n:ℝ)^r := by
    linarith only [powerBudget_le (n:=n) r,one_le_rpow hn hr.le]
  have hc := mul_le_mul hj (powerBudget_le (n:=n) z') (Nat.cast_nonneg _) (by positivity)
  rw [mul_assoc,← rpow_add hp] at hc
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  exact hc.trans (rpow_factor hp hz)

theorem room_times {u : ℝ} (hn : 1 ≤ (n:ℝ)) (ht : 2 ≤ (n:ℝ)^(u-t))
    (hg : 6 ≤ (n:ℝ)^(u-(r+(2+3*a)))) :
    powerBudget n t + 3 * powerBudget n r * powerBudget n (2+3*a) ≤ powerBudget n u := by
  have hp := zero_lt_one.trans_le hn
  have hc := mul_le_mul (powerBudget_le (n:=n) r) (powerBudget_le (n:=n) (2+3*a))
    (Nat.cast_nonneg _) (by positivity)
  rw [← rpow_add hp] at hc
  apply Nat.le_floor
  push_cast
  linarith only [rpow_factor hp ht, rpow_factor hp hg,hc,powerBudget_le (n:=n) t]

theorem room_shift (hn : 1 ≤ (n:ℝ)) (ha : 3 ≤ (n:ℝ)^a) :
    3 * powerBudget n (2+3*a) ≤ powerBudget n (2+4*a) := by
  have hp := zero_lt_one.trans_le hn
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_left (powerBudget_le _) (by norm_num : (0:ℝ)≤3)).trans
  exact rpow_factor hp (by rw [show 2+4*a-(2+3*a)=a by ring]; exact ha)

theorem cell_bound {β : ℝ} (hn : 1 ≤ (n:ℝ)) (hs : 0 < s)
    (hc : 2 ≤ (n:ℝ)^(β-s)) :
    (n:ℝ)^s ≤ powerBudget n β := by
  have h := rpow_factor (zero_lt_one.trans_le hn) hc
  have h' : (n:ℝ)^β < powerBudget n β + (1:ℝ) := Nat.lt_floor_add_one _
  linarith only [h,h',one_le_rpow hn hs.le]

end Cerny.Marker

