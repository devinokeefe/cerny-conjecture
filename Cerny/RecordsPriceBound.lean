module

public import Cerny.RecordsIteration

/-!
# Part 1.5. Consequences for a price optimum

The comparison estimate is applied at the actual minimizing length if it
lies beyond the chosen iterate. The linear error is absorbed whenever
20D ≤ pH. The second bound uses a larger power 2^(2^i) than the number of
states to bound the additive error by one.
-/

@[expose] public section

namespace DFA

open Cerny.RankGrowth

universe u v

variable {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ]
  {A : DFA α σ} {p : ℝ} {w : List α}

namespace PriceMinimizer

variable (hopt : A.PriceMinimizer p w)
include hopt

theorem length_le_of_price_budget {H : ℕ} (hp : 0 < p)
    (hH : (Fintype.card σ : ℝ) ≤ p * H) : w.length ≤ H := by
  have hle : (w.length : ℝ) ≤ H := le_of_mul_le_mul_left (hopt.price_le_card.trans hH) hp
  exact_mod_cast hle

theorem rankR_le_of_price_budget {H : ℕ} (hp : 0 < p)
    (hH : (Fintype.card σ : ℝ) ≤ p * H) :
    A.rankR H ≤ A.rank w := Nat.cast_le.mpr (A.minRank_le (hopt.length_le_of_price_budget hp hH))

theorem iterated_price {s H L₀ : ℕ} {U D : ℝ} (hcomp : A.WordComparison L₀ (1 / 2))
    (hp : 0 ≤ p) (hH : 0 < H) (hshort : w.length ≤ H)
    (hu : U = A.rankR H / 2) (hd : D = A.rankR s - A.rankR H)
    (hs : s ≤ H) (hsmall : 64 * D ≤ U) (habsorb : 20 * D ≤ p * H) (i : ℕ) :
    p * w.length ≤ 2 * p * time L₀ s i + U / 4 * (8 * D / U) ^ (2 ^ i) := by
  have hu' : 0 < U := by rw [hu]; exact half_pos (A.rankR_pos H)
  have hd' : 0 ≤ D := by rw [hd]; exact sub_nonneg.mpr (A.rankR_antitone hs)
  have hh : (0 : ℝ) < H := by exact_mod_cast hH
  let t := time L₀ s i
  have hm : A.rankR w.length + p * w.length ≤ A.rankR t + p * t := by
    have h := hopt.compare_minRank hp t
    rw [hopt.rank_eq_minRank hp] at h
    exact h
  rcases le_total t w.length with hlt | hlt
  · have hb := hcomp.rank_iteration hH hu hd hsmall i w.length hlt hshort
    have hc : 10 * D * w.length / H ≤ p * w.length / 2 := by
      rw [div_le_iff₀ hh]
      linarith only [mul_le_mul_of_nonneg_right habsorb (Nat.cast_nonneg w.length)]
    unfold t at hm
    linarith only [hb, hc, hm]
  have hle : (w.length : ℝ) ≤ t := by exact_mod_cast hlt
  have hnonneg : 0 ≤ U / 4 * (8 * D / U) ^ (2 ^ i) := by positivity
  have hbase : 0 ≤ p * (t : ℝ) := by positivity
  change p * w.length ≤ 2 * p * t + _
  linarith only [hnonneg, hbase, mul_le_mul_of_nonneg_left hle hp]

theorem iterated_price_one {s H L₀ : ℕ} (hcomp : A.WordComparison L₀ (1 / 2))
    (hp : 0 < p) (hprice : 20 * (Fintype.card σ : ℝ) ≤ p * H)
    (hs : s ≤ H) (hsmall : 64 * (A.rankR s - A.rankR H) ≤ A.rankR H / 2)
    (i : ℕ) (hi : Fintype.card σ ≤ 2 ^ (2 ^ i)) :
    p * w.length ≤ 2 * p * (2 : ℝ) ^ i * ((s : ℝ) + L₀) + 1 := by
  let U := A.rankR H / 2
  let D := A.rankR s - A.rankR H
  have hu : 0 < U := half_pos (A.rankR_pos H)
  have hd : 0 ≤ D := sub_nonneg.mpr (A.rankR_antitone hs)
  have hn : (0 : ℝ) < Fintype.card σ := by exact_mod_cast A.card_pos
  have hH : 0 < H := by
    by_contra! he
    rw [show H = 0 by omega, Nat.cast_zero, mul_zero] at hprice
    linarith
  have hshort := hopt.length_le_of_price_budget hp (H := H) (by linarith only [hprice, hn])
  have hD : 20 * D ≤ p * H := by
    unfold D
    linarith only [hprice, A.rankR_le_card s, A.rankR_pos H]
  have hb := hopt.iterated_price hcomp hp.le hH hshort (U := U) (D := D) rfl rfl hs hsmall hD i
  apply hb.trans
  apply add_le_add
  · have htime : time L₀ s i ≤ 2 ^ i * (s + L₀) := by rw [time_formula]; omega
    rw [mul_assoc (2 * p)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast htime) (by positivity)
  have hratio : 8 * D / U ≤ 1 / 2 := by
    rw [div_le_iff₀ hu]
    change 64 * D ≤ U at hsmall
    linarith only [hsmall, hu]
  have hpow := pow_le_pow_left₀ (by positivity) hratio (2 ^ i)
  apply (mul_le_mul_of_nonneg_left hpow (show 0 ≤ U / 4 by positivity)).trans
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
  have hi' : (Fintype.card σ : ℝ) ≤ (2 : ℝ) ^ (2 ^ i) := by exact_mod_cast hi
  unfold U
  linarith only [hi', hn, A.rankR_le_card H]

end PriceMinimizer

end DFA
