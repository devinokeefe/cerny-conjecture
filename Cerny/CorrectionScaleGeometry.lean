module

public import Cerny.CorrectionScaleGrid
public import Cerny.RecordsGrid

/-!
# S1. Numerical hypotheses of the rank iteration

The same spacing works at each automaton of the given size.
-/

@[expose] public section
noncomputable section

open Filter

namespace Cerny.Scale

open RankGrowth

universe u

theorem eventually_geometry {h : ℝ} (hh : 0 < h) :
    ∃ a b : ℝ, ∃ k : ℕ, 0 < b ∧ b < h ∧
      ∀ᶠ n : ℕ in atTop, ∃ i : ℕ,
        3 * times n a b k ≤ powerBudget n (2+h) ∧
        ∀ {ι : Type u} (A : DFA ι (Fin n)),
          20 ≤ A.rankR (times n a b k) - A.rankR (powerBudget n (2+h)) →
          64 * (A.rankR (times n a b 0) - A.rankR (powerBudget n (2+h))) ≤
            A.rankR (powerBudget n (2+h)) / 2 →
          Grid A (times n a b) k i (powerBudget n (2+h)) ((n:ℝ)^b) := by
  let b := h / 4
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / b)
  let a := b / ((k:ℝ)+1)
  have hb : 0 < b := by unfold b; positivity
  have ha : 0 < a := by unfold a; positivity
  have he : 3 * b + ((k:ℝ)+1) * a ≤ h := by
    unfold a
    rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) + 1 ≠ 0)]
    unfold b
    linarith
  have hat : Tendsto (fun n : ℕ => (n:ℝ)^(a/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos ha)).comp tendsto_natCast_atTop_atTop
  have hbt : Tendsto (fun n : ℕ => (n:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  refine ⟨a, b, k, hb, by unfold b; linarith only [hh], ?_⟩
  filter_upwards [hat.eventually (eventually_ge_atTop 2), hbt.eventually
    (eventually_ge_atTop 400), eventually_iteration_index (half_pos ha),
    eventually_ge_atTop 5] with n ht ht' hi hn
  obtain ⟨i, hi, hstep⟩ := hi
  have hi' : 3 ≤ 2^i := by
    by_contra! h
    have hl : (2:ℕ)^(2^i) ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hr := Real.one_le_rpow hn' hb.le
  have hroom := time_room hn' ha.le hb.le hi ht ht' he
  refine ⟨i, time_separation hr hi' hroom, fun A hl hs => ⟨time_base hn' ha.le hb.le _,
    fun j _ => time_spacing hn' ha.le hb.le hi ht j, hi', hstep, hr, ?_, hroom, hl, hs⟩⟩
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have hu := Real.rpow_le_rpow_of_exponent_le hn'
    (show (1:ℝ) ≤ b*k by linarith only [(div_lt_iff₀ hb).mp hk])
  rwa [Real.rpow_one] at hu

end Cerny.Scale
