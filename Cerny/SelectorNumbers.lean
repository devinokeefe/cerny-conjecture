module

public import Cerny.SelectorPoint
public import Cerny.PhaseSetup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# Case B, Part 3.1. Explicit comparison sizes

Write s = n^θ. The first comparison takes floor(n/(4s)) steps, the
first-hit argument takes floor(s²) passages, and the second comparison
takes floor(n/s⁴⁰) steps. All inequalities here are finite.
-/

@[expose] public section

noncomputable section

namespace Cerny.Selector

def firstSteps (n : ℕ) (s : ℝ) : ℕ := ⌊(n : ℝ) / (4 * s)⌋₊

def passages (s : ℝ) : ℕ := ⌊s ^ 2⌋₊

def secondSteps (n : ℕ) (s : ℝ) : ℕ := ⌊(n : ℝ) / s ^ 40⌋₊

variable {n r : ℕ} {s δ β : ℝ}

theorem floor_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  linarith only [hx, Nat.lt_floor_add_one x]

theorem firstSteps_le (n : ℕ) (hs : 8 ≤ s) : firstSteps n s ≤ n := by
  have hp : 0 < s := by linarith
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Nat.floor_le (show 0 ≤ (n : ℝ) / (4 * s) by positivity)).trans
  exact div_le_self (Nat.cast_nonneg _) (by linarith)

theorem secondSteps_le (n : ℕ) (hs : 8 ≤ s) : secondSteps n s ≤ n := by
  have hp : 0 < s := by linarith
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Nat.floor_le (show 0 ≤ (n : ℝ) / s ^ 40 by positivity)).trans
  exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))

theorem passages_pos (hs : 8 ≤ s) : 1 ≤ passages s :=
  Nat.le_floor (by push_cast; nlinarith)

theorem firstSteps_lower (hs : 8 ≤ s) (hn : s ^ 41 ≤ (n : ℝ)) :
    (n : ℝ) / (8 * s) ≤ firstSteps n s := by
  have hp : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have htwo : 2 ≤ (n : ℝ) / (4 * s) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ ((pow_le_pow_right₀ hs1 (by decide : (2 : ℕ) ≤ 41)).trans hn)
    nlinarith
  exact (show (n : ℝ) / (8 * s) = n / (4 * s) / 2 by ring).trans_le (floor_half htwo)

theorem secondSteps_lower (hs : 8 ≤ s) (hn : s ^ 41 ≤ (n : ℝ)) :
    s / 2 ≤ secondSteps n s := by
  have hp : 0 < s := by linarith
  have hle : s ≤ (n : ℝ) / s ^ 40 := by
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact hn
  exact (div_le_div_of_nonneg_right hle (by norm_num)).trans
    (floor_half ((show 2 ≤ s by linarith).trans hle))

theorem first_gain (hδ : 0 < δ) (hs : 8 ≤ s) (hn : s ^ 41 ≤ (n : ℝ))
    (hr : δ * n ≤ (r : ℝ)) (hbig : 32 < δ * s) :
    (n : ℝ) < ((firstSteps n s : ℝ) / (2 * n)) * r * passages s := by
  have hp : 0 < s := by linarith
  have hn' : (0 : ℝ) < n := (pow_pos hp 41).trans_le hn
  have hm : s ^ 2 / 2 ≤ (passages s : ℝ) := floor_half (by nlinarith)
  calc
    (n : ℝ) < (n : ℝ) * (δ * s / 32) :=
      lt_mul_of_one_lt_right hn' (by linarith)
    _ = ((n : ℝ) / (8 * s) / (2 * n)) * (δ * n) * (s ^ 2 / 2) := by field_simp; norm_num
    _ ≤ _ := by
      gcongr
      exact firstSteps_lower hs hn

theorem second_gain (hδ : 0 < δ) (hβ : 0 < β) (hs : 8 ≤ s)
    (hn : s ^ 41 ≤ (n : ℝ)) (hr : δ * n ≤ (r : ℝ)) (hbig : 4 < δ * β * s) :
    (1 : ℝ) < ((secondSteps n s : ℝ) / (2 * n)) * r * β := by
  have hp : 0 < s := by linarith
  have hn' : (0 : ℝ) < n := (pow_pos hp 41).trans_le hn
  calc
    (1 : ℝ) < δ * β * s / 4 := by linarith
    _ = (s / 2 / (2 * n)) * (δ * n) * β := by field_simp; norm_num
    _ ≤ _ := by
      gcongr
      exact secondSteps_lower hs hn

end Cerny.Selector
