module

public import Cerny.RecordsRegular

/-!
# S1. Integer bounds for the prescribed loss and word length

The loss is controlled at each fixed interior exponent h, using a
later exponent h + 2δ. The reference horizon used to build the word
only needs to lie below n^(2+ρ/4).
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Scale

variable {n : ℕ} {h δ ρ : ℝ}

theorem loss_horizon (hn : 1 ≤ (n : ℝ)) (hh : 0 ≤ h)
    (hX : 440 ≤ (n : ℝ) ^ δ) (hY : 4 ≤ (n : ℝ) ^ (1 - δ)) :
    11 * powerBudget n h ≤ powerBudget n (h + 2 * δ) ∧
    1 + 10 * (n : ℝ) * ((11 * powerBudget n h : ℕ) : ℝ) / powerBudget n (h + 2 * δ) ≤
      (powerBudget n (1 - δ) : ℝ) := by
  let H := powerBudget n h
  let K := powerBudget n (h + 2 * δ)
  let X := (n : ℝ) ^ δ
  let Y := (n : ℝ) ^ (1 - δ)
  have hn' := zero_lt_one.trans_le hn
  have hx : 440 ≤ X := hX
  have hy : 4 ≤ Y := hY
  have hx' : 0 < X := by linarith only [hx]
  have hy' : 0 < Y := by linarith only [hy]
  have he : Y * X = n := by
    unfold Y X
    rw [← Real.rpow_add hn', sub_add_cancel, Real.rpow_one]
  have hH : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_rpow hn hh)
  have hHr : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hscale : 220 * (H : ℝ) * X ≤ K := by
    have hmul : 440 * (H : ℝ) * X ≤ (n : ℝ) ^ (h + 2 * δ) := by
      apply (mul_le_mul_of_nonneg_right
        (mul_le_mul hx (powerBudget_le h) (Nat.cast_nonneg H) hx'.le) hx'.le).trans_eq
      unfold X
      rw [← Real.rpow_add hn', ← Real.rpow_add hn']
      congr 1
      ring
    have hf : (n : ℝ) ^ (h + 2 * δ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hmul, hf, hx, mul_le_mul_of_nonneg_right hHr hx'.le]
  have hlarge : 11 * (H : ℝ) ≤ K := by
    linarith only [hscale, hHr, mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg H)]
  have hK : 0 < (K : ℝ) := by linarith only [hlarge, hHr]
  refine ⟨by exact_mod_cast hlarge, ?_⟩
  have hhalf : 10 * (n : ℝ) * ((11 * H : ℕ) : ℝ) / K ≤ Y / 2 := by
    rw [div_le_iff₀ hK, Nat.cast_mul, Nat.cast_ofNat, ← he]
    linarith only [mul_le_mul_of_nonneg_left hscale hy'.le]
  have hf : Y < (powerBudget n (1 - δ) : ℝ) + 1 := Nat.lt_floor_add_one _
  change 1 + 10 * (n : ℝ) * ((11 * H : ℕ) : ℝ) / K ≤ _
  linarith only [hhalf, hy, hf]

theorem return_horizon (hn : 0 < (n : ℝ)) (hR : 12 ≤ (n : ℝ) ^ (ρ / 4)) :
    12 * (powerBudget n (2 + ρ / 4) : ℝ) ≤ (n : ℝ) ^ ρ * (n : ℝ) ^ (2 - ρ / 2) := by
  refine (mul_le_mul hR (powerBudget_le _) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hn, ← Real.rpow_add hn]
  congr 1
  ring

theorem eventually_horizons (hh : 0 ≤ h) (hd : 0 < δ) (hd' : δ < 1) (hr : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop,
    11 * powerBudget n h ≤ powerBudget n (h + 2 * δ) ∧
    1 + 10 * (n : ℝ) * ((11 * powerBudget n h : ℕ) : ℝ) / powerBudget n (h + 2 * δ) ≤
      (powerBudget n (1 - δ) : ℝ) ∧
    12 * (powerBudget n (2 + ρ / 4) : ℝ) ≤ (n : ℝ) ^ ρ * (n : ℝ) ^ (2 - ρ / 2) := by
  have grow (a : ℝ) (ha : 0 < a) (C : ℝ) :
      ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)
  filter_upwards [eventually_ge_atTop 1, grow _ hd 440,
    grow _ (sub_pos.mpr hd') 4, grow (ρ / 4) (by positivity) 12] with n hn hx hy hz
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨ha, hb⟩ := loss_horizon hn' hh hx hy
  exact ⟨ha, hb, return_horizon (zero_lt_one.trans_le hn') hz⟩

end Cerny.Scale
