module

public import Cerny.ChartStable
public import Cerny.ChartPhase

/-!
# Case B, Part 6.3. A uniform stable budget

Choose the grid using only the input density and θmin. All grid
endpoints lie between powers 2−19 θmin and 2−18 θmin, after the
one-state mixer and before the protection cutoff. The power d governing
both the length margin and the loss is fixed before the size threshold.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Chart

universe u

variable {n : ℕ} {d : ℝ}

theorem eventually_grid_index (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 22 ≤ (n : ℝ) ^ d ∧
      ∃ i : ℕ, 3 * (2 : ℝ) ^ i ≤ (n : ℝ) ^ d ∧ n ≤ 2 ^ (2 ^ i) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (d / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hd)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually (eventually_ge_atTop 22),
    RankGrowth.eventually_iteration_index (half_pos hd)] with n hn hbig hidx
  obtain ⟨i, hi, hi'⟩ := hidx
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨hbig.trans (Real.rpow_le_rpow_of_exponent_le hn1 (half_le_self hd.le)), i, ?_, hi'⟩
  calc
    _ ≤ (n : ℝ) ^ (d / 2) * (n : ℝ) ^ (d / 2) :=
      mul_le_mul (by linarith only [hbig]) hi (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hn', add_halves]

theorem error_le_smoothing (hn : (1 : ℝ) ≤ n) :
    (n : ℝ) ^ (-12 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by
  have he := Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-12 : ℝ) ≤ -2)
  simpa only [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two, one_div] using he

variable {δ θmin : ℝ}

theorem eventually_stable_image (hδ : 0 < δ) (hmin : 0 < θmin)
    (ht : θmin ≤ 1 / 100000) :
    ∃ d : ℝ, 0 < d ∧ d ≤ θmin ∧
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type u) (A : DFA α (Fin n)) (R : Finset (Fin n)) (T : ℕ),
      A.StronglyConnected → δ * n ≤ (R.card : ℝ) →
      A.Protected R (powerBudget n (2 - 18 * θmin)) →
      T ≤ powerBudget n (2 - 19 * θmin) →
      HasMixer A T ((n : ℝ) ^ (-12 : ℝ)) →
      Nonempty (StableImage A R T (powerBudget n (2 - 18 * θmin)) ((n : ℝ) ^ d)) := by
  obtain ⟨m, hml⟩ := exists_nat_gt (128 / δ)
  have hm := ((div_lt_iff₀ hδ).mp hml).le
  let d := θmin / (3 * ((m : ℝ) + 1))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ θmin := div_le_self hmin.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  let p := 2 - 19 * θmin
  have hp : 1 ≤ p := by unfold p; linarith only [ht]
  have he : grid p (3 * d) m = 2 - 18 * θmin := by
    unfold grid p d
    field_simp
    ring
  refine ⟨d, hd, hd', ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_grid_index hd] with n hn hidx
  obtain ⟨hx, i, hi, hn'⟩ := hidx
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxn : (n : ℝ) ^ d ≤ (n : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (show d ≤ 1 by linarith only [hd', ht])).trans_eq
      (Real.rpow_one _)
  intro α A R T hc hr hprot hT hmixer
  have hcomp := hmixer.wordComparison hc (by rw [Fintype.card_fin]; exact error_le_smoothing hn1)
  rw [Fintype.card_fin] at hcomp
  rw [← he] at hprot ⊢
  exact stableImage_of_grid hcomp hd.le hp hT hprot hr hm hx hxn hi hn'

end Cerny.Chart
