module

public import Cerny.ChartWindow

/-!
# Case B, Part 6.1. The stable image window

Modified copy of `Cerny/ChartWindow.lean`. `eventually_grid_index` becomes `grid_index_at`
and `eventually_stable_image` becomes `stable_image_at`, with their size conditions as
hypotheses. The grid count `m` of `eventually_stable_image` is fixed as
`stableCount δ = ⌊128/δ⌋ + 1` (his `exists_nat_gt (128/δ)`), so the exponent is the explicit
`stableExp δ θmin = θmin / (3 (stableCount δ + 1))`.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Chart

open Cerny Cerny.Chart

universe u

variable {n : ℕ} {d : ℝ}

theorem grid_index_at (hd : 0 < d) (hn : 0 < n) (hbig : 22 ≤ (n : ℝ) ^ (d / 2))
    (hidx : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (d / 2) ∧ n ≤ 2 ^ (2 ^ i)) :
    22 ≤ (n : ℝ) ^ d ∧
      ∃ i : ℕ, 3 * (2 : ℝ) ^ i ≤ (n : ℝ) ^ d ∧ n ≤ 2 ^ (2 ^ i) := by
  obtain ⟨i, hi, hi'⟩ := hidx
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨hbig.trans (Real.rpow_le_rpow_of_exponent_le hn1 (half_le_self hd.le)), i, ?_, hi'⟩
  calc
    _ ≤ (n : ℝ) ^ (d / 2) * (n : ℝ) ^ (d / 2) :=
      mul_le_mul (by linarith only [hbig]) hi (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn', add_halves]

variable {δ θmin : ℝ}

/-- The grid count of `Cerny.Chart.eventually_stable_image`. -/
def stableCount (δ : ℝ) : ℕ := ⌊128 / δ⌋₊ + 1

/-- The exponent of `Cerny.Chart.eventually_stable_image`. -/
def stableExp (δ θmin : ℝ) : ℝ := θmin / (3 * ((stableCount δ : ℝ) + 1))

theorem stableExp_pos (hmin : 0 < θmin) : 0 < stableExp δ θmin := by
  unfold stableExp; positivity

theorem stableExp_le (hmin : 0 < θmin) : stableExp δ θmin ≤ θmin :=
  div_le_self hmin.le (by linarith [Nat.cast_nonneg (α := ℝ) (stableCount δ)])

theorem stable_image_at (hδ : 0 < δ) (hmin : 0 < θmin) (ht : θmin ≤ 1 / 100000)
    (hn : 1 ≤ n) (hbig : 22 ≤ (n : ℝ) ^ (stableExp δ θmin / 2))
    (hidx : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (stableExp δ θmin / 2) ∧ n ≤ 2 ^ (2 ^ i)) :
    ∀ (α : Type u) (A : DFA α (Fin n)) (R : Finset (Fin n)) (T : ℕ),
      A.StronglyConnected → δ * n ≤ (R.card : ℝ) →
      A.Protected R (powerBudget n (2 - 18 * θmin)) →
      T ≤ powerBudget n (2 - 19 * θmin) →
      HasMixer A T ((n : ℝ) ^ (-12 : ℝ)) →
      Nonempty (StableImage A R T (powerBudget n (2 - 18 * θmin))
        ((n : ℝ) ^ stableExp δ θmin)) := by
  let m := stableCount δ
  have hml : 128 / δ < m := by
    unfold m stableCount; push_cast; exact Nat.lt_floor_add_one _
  have hm := ((div_lt_iff₀ hδ).mp hml).le
  let d := stableExp δ θmin
  have hd : 0 < d := stableExp_pos hmin
  have hd' : d ≤ θmin := stableExp_le hmin
  let p := 2 - 19 * θmin
  have hp : 1 ≤ p := by unfold p; linarith only [ht]
  have he : grid p (3 * d) m = 2 - 18 * θmin := by
    unfold grid p d stableExp m
    field_simp
    ring
  obtain ⟨hx, i, hi, hn'⟩ := grid_index_at hd (by omega) hbig hidx
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxn : (n : ℝ) ^ d ≤ (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (show d ≤ 1 by linarith only [hd', ht])).trans_eq
      (Real.rpow_one _)
  intro α A R T hc hr hprot hT hmixer
  have hcomp := hmixer.wordComparison hc (by rw [Fintype.card_fin]; exact error_le_smoothing hn1)
  rw [Fintype.card_fin] at hcomp
  rw [← he] at hprot ⊢
  exact stableImage_of_grid hcomp hd.le hp hT hprot hr hm hx hxn hi hn'

end Cerny.Effective.Chart
