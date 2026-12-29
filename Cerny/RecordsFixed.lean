module

public import Cerny.RecordsTerminal
public import Cerny.RecordsPriceBound

/-!
# Part 1, R2. Finite estimates at a fixed cubic cutoff

At a fixed denominator j+1 use the constant multiplier P = 40(j+1).
The rank iteration then bounds the normalized minimizing length against
each finer denominator and every iteration count.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny

def fixedMultiplier (j : ℕ) : ℝ := 40 * ((j : ℝ) + 1)

theorem one_le_fixedMultiplier (j : ℕ) : 1 ≤ fixedMultiplier j := by
  unfold fixedMultiplier
  linarith only [Nat.cast_nonneg (α := ℝ) j]

theorem fixed_price_covers {n j : ℕ} (hn : 2 * (j + 1) ≤ n) :
    20 * (n : ℝ) ≤ fixedMultiplier j / (n : ℝ) ^ 2 * cubicBudget n j := by
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hn1 (by decide)
  have hj : 2 * ((j : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn
  have hy : 2 ≤ (n : ℝ) ^ 3 / ((j : ℝ) + 1) :=
    (le_div_iff₀ (by positivity)).mpr (hj.trans hn3)
  have hfloor : (n : ℝ) ^ 3 / ((j : ℝ) + 1) <
      (cubicBudget n j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhalf : (n : ℝ) ^ 3 / ((j : ℝ) + 1) ≤ 2 * cubicBudget n j := by
    linarith only [hy, hfloor]
  rw [div_le_iff₀ (by positivity)] at hhalf
  rw [fixedMultiplier, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hhalf]

end Cerny

namespace DFA.PriceMinimizer

open Cerny Cerny.RankGrowth

universe u

variable {α : Type u} {n : ℕ} {A : DFA α (Fin n)} {w : List α} {P : ℝ}

/-- A bound retaining the dependence on both m and k. -/
theorem fixed_length_bound (hc : A.StronglyConnected)
    (hw : A.PriceMinimizer (P / (n : ℝ) ^ 2) w) (hP : 1 ≤ P)
    {m H : ℕ} (hprice : 20 * (n : ℝ) ≤ P / (n : ℝ) ^ 2 * H)
    (hs : cubicBudget n m ≤ H)
    (hsmall : 64 * (A.rankR (cubicBudget n m) - A.rankR H) ≤ A.rankR H / 2)
    (k : ℕ) :
    (w.length : ℝ) / (n : ℝ) ^ 3 ≤
      2 * (2 : ℝ) ^ k * (1 / ((m : ℝ) + 1) + 1 / n) + (1 / 2) ^ (2 ^ k) := by
  have hn : (0 : ℝ) < n := by
    have hn' := A.card_pos
    rw [Fintype.card_fin] at hn'
    exact_mod_cast hn'
  let s := cubicBudget n m
  let U := A.rankR H / 2
  let D := A.rankR s - A.rankR H
  let p := P / (n : ℝ) ^ 2
  let q : ℝ := (1 / 2) ^ (2 ^ k)
  have hP0 : 0 < P := by linarith
  have hp : 0 < p := by unfold p; positivity
  have hu : 0 < U := half_pos (A.rankR_pos H)
  have hd : 0 ≤ D := sub_nonneg.mpr (A.rankR_antitone hs)
  change 20 * (n : ℝ) ≤ p * H at hprice
  have hnh : 0 < H := by
    by_contra! h
    rw [show H = 0 by omega, Nat.cast_zero, mul_zero] at hprice
    linarith
  have hlen := hw.length_le_of_price_budget hp (H := H) (by
    rw [Fintype.card_fin]
    exact le_trans (by linarith only [hn]) hprice)
  have hcap : A.rankR s ≤ (n : ℝ) := by simpa using A.rankR_le_card s
  have hcap' : U ≤ (n : ℝ) := by
    have h1 : A.rankR H ≤ (n : ℝ) := by simpa using A.rankR_le_card H
    unfold U
    linarith only [h1, hn]
  have hD : 20 * D ≤ p * H := by
    unfold D
    linarith only [hprice, hcap, A.rankR_pos H]
  have hcmp : A.WordComparison (n ^ 2) (1 / 2) := by simpa using hc.quadratic_comparison
  have hb := hw.iterated_price hcmp hp.le hnh hlen (U := U) (D := D) rfl rfl hs hsmall hD k
  have hrat : 8 * D / U ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hu]
    change 64 * D ≤ U at hsmall
    linarith only [hsmall, hu]
  have hq : (8 * D / U) ^ (2 ^ k) ≤ q := pow_le_pow_left₀ (by positivity) hrat _
  have hU : U / 4 ≤ P * (n : ℝ) := by
    linarith only [hcap', hn, mul_le_mul_of_nonneg_right hP hn.le]
  have hq' := mul_le_mul hU hq (by positivity) (by positivity)
  have htime : (time (n ^ 2) s k : ℝ) ≤ (2 : ℝ) ^ k * ((s : ℝ) + (n : ℝ) ^ 2) := by
    have ht : time (n ^ 2) s k ≤ 2 ^ k * (s + n ^ 2) := by rw [time_formula]; omega
    exact_mod_cast ht
  have hc' : p * w.length ≤ p *
      (2 * (2 : ℝ) ^ k * ((s : ℝ) + (n : ℝ) ^ 2) + (n : ℝ) ^ 3 * q) := by
    have hp' : P * (n : ℝ) = p * (n : ℝ) ^ 3 := by
      unfold p
      field_simp
    rw [hp'] at hq'
    change p * w.length ≤ 2 * p * time (n ^ 2) s k + U / 4 * (8 * D / U) ^ (2 ^ k) at hb
    linarith only [hb, hq', mul_le_mul_of_nonneg_left htime (show 0 ≤ 2 * p by positivity)]
  apply (div_le_div_of_nonneg_right (le_of_mul_le_mul_left hc' hp) (pow_nonneg hn.le 3)).trans
  have hdiv : ((s : ℝ) + (n : ℝ) ^ 2) / (n : ℝ) ^ 3 ≤
      1 / ((m : ℝ) + 1) + 1 / n := by
    rw [add_div]
    apply add_le_add (cubicBudget_div_le hn m)
    exact le_of_eq (by field_simp)
  rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 3 hn.ne')]
  exact add_le_add (mul_le_mul_of_nonneg_left hdiv (by positivity)) le_rfl

/-- The rank upper bound requires only a fixed comparison budget. -/
theorem fixed_rank_bound (hw : A.PriceMinimizer (P / (n : ℝ) ^ 2) w) (hP : 1 ≤ P)
    (m : ℕ) :
    (A.rank w : ℝ) / n ≤ A.rankR (cubicBudget n m) / n + P * (1 / ((m : ℝ) + 1)) := by
  have hn : (0 : ℝ) < n := by
    have hn' := A.card_pos
    rw [Fintype.card_fin] at hn'
    exact_mod_cast hn'
  have hP0 : 0 < P := by linarith
  have hp : 0 ≤ P / (n : ℝ) ^ 2 := by positivity
  have hb := hw.compare_minRank hp (cubicBudget n m)
  have hh : (A.rank w : ℝ) ≤ A.rankR (cubicBudget n m) +
      P / (n : ℝ) ^ 2 * cubicBudget n m :=
    (le_add_of_nonneg_right (mul_nonneg hp (Nat.cast_nonneg _))).trans hb
  apply (div_le_div_of_nonneg_right hh hn.le).trans
  rw [add_div]
  apply add_le_add le_rfl
  have hr := mul_le_mul_of_nonneg_left (cubicBudget_div_le hn m) hP0.le
  apply le_trans _ hr
  exact le_of_eq (by field_simp)

end DFA.PriceMinimizer
