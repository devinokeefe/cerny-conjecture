module

public import Cerny.PhaseRowanReadout
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rowan. A reference law for rare integer discrepancies
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Finset Real
open scoped Classical

/-- A product reference law on a finite array of answers. -/
def arrayLaw (I : Type*) [Fintype I] {T : Type*} [Fintype T]
    (q : FiniteLaw T) : FiniteLaw (I → T) where
  wt x := ∏ i, q.wt (x i)
  nonneg x := prod_nonneg fun _ _ => q.nonneg _
  sum_eq_one := by
    rw [← Fintype.prod_sum (κ := fun _ : I => T) (fun _ t => q.wt t)]
    simp only [q.sum_eq_one, prod_const_one]

/-- The extra uniform component has weight at most 1/n.
It gives a positive code probability to every possible answer. -/
def answerLaw {n : ℕ} (hn : 0 < n) (k : Fin (2*n + 1)) :
    FiniteLaw (Fin (2*n + 1)) where
  wt x := (flag (x = k) + 1 / ((↑(2*n+1) : ℝ) * n)) / (1 + 1 / (n : ℝ))
  nonneg x := div_nonneg (add_nonneg (flag_nonneg _) (by positivity)) (by positivity)
  sum_eq_one := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [div_eq_mul_inv]
    have heq : (∑ x, flag (x = k)) = 1 := by
      rw [← FiniteLaw.sum_flag_self k]
      exact Finset.sum_congr rfl fun x _ => by rw [eq_comm (a := x)]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, heq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

variable {n : ℕ}

theorem answer_pos (hn : 0 < n) (k x : Fin (2*n + 1)) :
    0 < (answerLaw hn k).wt x :=
  div_pos (add_pos_of_nonneg_of_pos (flag_nonneg _) (by positivity)) (by positivity)

theorem log_four_ge (hn : 0 < n) : 1 / 2 ≤ log (4 * (n : ℝ)) := by
  have hx : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₁ : 0 < 4 * (n : ℝ) := by positivity
  have h₂ : (4 * (n : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hx])
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h₁)
  rw [Real.log_inv] at h
  linarith only [h, h₂]

theorem answer_cost (hn : 0 < n) (k x : Fin (2*n + 1)) :
    -log ((answerLaw hn k).wt x) ≤
      1 / (n : ℝ) + 2 * log (4 * (n : ℝ)) * flag (x ≠ k) := by
  let a := (↑(2*n+1) : ℝ) * n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < a := by unfold a; positivity
  have hl := Real.log_le_sub_one_of_pos
    (show 0 < 1 + 1 / (n : ℝ) by positivity)
  change -log ((flag (x = k) + 1 / a) / (1 + 1 / (n : ℝ))) ≤ _
  rw [Real.log_div (add_pos_of_nonneg_of_pos (flag_nonneg _) (by positivity)).ne'
    (by positivity)]
  by_cases hx : x = k
  · rw [flag_of_true hx, flag_of_false (not_not.mpr hx), mul_zero, add_zero]
    have hb := Real.log_nonneg (show 1 ≤ 1 + 1 / a by linarith [one_div_pos.mpr ha])
    linarith only [hl, hb]
  rw [flag_of_false hx, zero_add, flag_of_true hx, mul_one, one_div, Real.log_inv]
  have ha' : a ≤ (4 * (n : ℝ)) ^ 2 := by
    have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    unfold a
    push_cast
    nlinarith only [h₁]
  have h₂ := Real.log_le_log ha ha'
  rw [Real.log_pow, Nat.cast_ofNat] at h₂
  linarith only [h₂, hl]

end Cerny.Rowan
