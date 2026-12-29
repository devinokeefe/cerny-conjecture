module

public import Cerny.CaseB
public import Cerny.LocalInput

/-!
# S1. Power-spaced budgets on the first open interval

For each fixed h in the small positive exponent range the grid is
chosen before the automaton. Its largest element lies strictly below
the comparison horizon. All lower bounds hold for the actual floors.
-/

@[expose] public section
noncomputable section

open Filter

namespace Cerny.Scale

variable {n i k : ℕ} {a b h : ℝ}

/-- The grid starts at exponent 2+b and each step adds a. -/
def times (n : ℕ) (a b : ℝ) (j : ℕ) : ℕ :=
  powerBudget n (2 + b + j * a)

@[simp] theorem times_zero (n : ℕ) (a b : ℝ) : times n a b 0 = powerBudget n (2+b) := by
  simp [times]

theorem time_bound (n j : ℕ) (a b : ℝ) :
    (times n a b j : ℝ) ≤ (n:ℝ) ^ (2 + b + j * a) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem time_base (hn : (1:ℝ) ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    n^2 ≤ times n a b j := by
  apply Nat.le_floor
  rw [Nat.cast_pow, ← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hn
    (by linarith only [hb, mul_nonneg (Nat.cast_nonneg j) ha])

theorem time_pair (hn : (1:ℝ) ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : (2:ℝ) ^ i ≤ (n:ℝ) ^ (a/2)) (ht : 2 ≤ (n:ℝ) ^ (a/2)) (j : ℕ) :
    ((2^i * (times n a b j + n^2) : ℕ) : ℝ) ≤ (n:ℝ) ^ (2 + b + (j + 1) * a) := by
  have hn₀ := zero_lt_one.trans_le hn
  have hc : (((times n a b j + n^2 : ℕ) : ℝ)) ≤
      (n:ℝ) ^ (a/2) * ((n:ℝ) ^ (2 + b + j * a)) := by
    have h₁ : ((n^2:ℕ):ℝ) ≤ times n a b j := Nat.cast_le.mpr (time_base hn ha hb j)
    have h₂ := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hn₀.le (2 + b + j * a))
    rw [Nat.cast_add]
    linarith only [h₁, h₂, time_bound n j a b]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine (mul_le_mul hi hc (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
  congr 1
  ring

theorem time_spacing (hn : (1:ℝ) ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : (2:ℝ) ^ i ≤ (n:ℝ) ^ (a/2)) (ht : 2 ≤ (n:ℝ) ^ (a/2)) (j : ℕ) :
    2^i * (times n a b j + n^2) ≤ times n a b (j+1) := by
  apply Nat.le_floor
  rw [Nat.cast_add, Nat.cast_one]
  exact time_pair hn ha hb hi ht j

theorem time_room (hn : (1:ℝ) ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : (2:ℝ) ^ i ≤ (n:ℝ) ^ (a/2)) (ht : 2 ≤ (n:ℝ) ^ (a/2))
    (hb' : 400 ≤ (n:ℝ) ^ b) (he : 3 * b + (k + 1) * a ≤ h) :
    200 * (n:ℝ)^b * ((2^i * (times n a b k + n^2) : ℕ) : ℝ) ≤
      powerBudget n (2+h) := by
  have hn₀ := zero_lt_one.trans_le hn
  have ht' := time_pair hn ha hb hi ht k
  have hv := mul_le_mul hb' ht' (Nat.cast_nonneg _) (Real.rpow_nonneg hn₀.le b)
  have hw := mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hn₀.le b)
  rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀] at hw
  have hm := hw.trans (Real.rpow_le_rpow_of_exponent_le hn
    (show b + (b + (2 + b + ((k:ℝ)+1) * a)) ≤ 2 + h by linarith only [he]))
  have hh : 2 ≤ (n:ℝ)^(2+h) := by
    have hg := Real.rpow_le_rpow_of_exponent_le hn
      (show b ≤ 2+h by
        linarith only [he, hb, mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) ha])
    linarith only [hb', hg]
  have hf : (n:ℝ)^(2+h) < (powerBudget n (2+h) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith only [hh, hf, hm]

theorem time_separation {T H : ℕ} {R : ℝ}
    (hr : 1 ≤ R) (hi : 3 ≤ 2^i)
    (hroom : 200 * R * ((2^i * (T+n^2) : ℕ) : ℝ) ≤ H) : 3 * T ≤ H := by
  have hs := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (2^i * (T + n^2)))
  have hu : 3 * T ≤ 2^i * (T + n^2) := Nat.mul_le_mul hi (Nat.le_add_right _ _)
  have hv : (H:ℝ) ≥ ((2^i * (T + n^2) : ℕ) : ℝ) := by
    linarith only [hroom, hs, Nat.cast_nonneg (α := ℝ) (2^i * (T+n^2))]
  exact hu.trans (Nat.cast_le.mp hv)

end Cerny.Scale
