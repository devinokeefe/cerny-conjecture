module

public import Cerny.RecordsRegular

/-!
# Part 1, R2. Explicit interior price estimates

For 2 ≤ a < Q < d < 3 let s and H be the floored powers a and d.
A price n^(1−Q) controls both the rank and the length of every global
optimizer, provided the rank loss from s to H satisfies the finite
iteration threshold. The length bound is 9 n^a log₂(n).
-/

@[expose] public section

noncomputable section

namespace Cerny.RankGrowth

theorem logarithmic_index {n : ℕ} (hn : 2 ≤ (n : ℝ)) :
    ∃ i : ℕ, (2 : ℝ) ^ i ≤ 2 * (Real.log n / Real.log 2) ∧ n ≤ 2 ^ (2 ^ i) := by
  have htwo := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1 : 1 ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ htwo, one_mul]
    exact Real.log_le_log (by norm_num) hn
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
  refine ⟨k + 1, ?_, ?_⟩
  · rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hk (by norm_num)
  have hlog : Real.log n ≤ Real.log ((2 : ℝ) ^ (2 ^ (k + 1) : ℕ)) := by
    rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact (div_le_iff₀ htwo).mp hk'.le
  have hn0 : (0 : ℝ) < n := by linarith
  exact_mod_cast (Real.log_le_log_iff hn0 (by positivity)).mp hlog

theorem power_budget_covers {n : ℕ} {Q d : ℝ}
    (hn : 2 ≤ (n : ℝ)) (hd : 1 ≤ d) (hlarge : 40 ≤ (n : ℝ) ^ (d - Q)) :
    20 * (n : ℝ) ≤ (n : ℝ) ^ (1 - Q) * powerBudget n d := by
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hd' : 2 ≤ (n : ℝ) ^ d := by
    have h := Real.rpow_le_rpow_of_exponent_le hn1 hd
    rw [Real.rpow_one] at h
    exact hn.trans h
  have hfloor : (n : ℝ) ^ d < (powerBudget n d : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hhalf : (n : ℝ) ^ d ≤ 2 * (powerBudget n d : ℝ) := by linarith only [hd', hfloor]
  have hmul := mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hn0.le (1 - Q))
  have he : (n : ℝ) ^ (1 - Q) * (n : ℝ) ^ d = (n : ℝ) * (n : ℝ) ^ (d - Q) := by
    rw [← Real.rpow_add hn0, show 1 - Q + d = 1 + (d - Q) by ring,
      Real.rpow_add hn0, Real.rpow_one]
  rw [he] at hmul
  linarith only [hmul, mul_le_mul_of_nonneg_left hlarge hn0.le]

end Cerny.RankGrowth

namespace DFA.PriceMinimizer

open Cerny Cerny.RankGrowth

universe u

variable {α : Type u} {n : ℕ} {A : DFA α (Fin n)} {w : List α}

theorem interior_length {a Q d : ℝ} (hopt : A.PriceMinimizer ((n : ℝ) ^ (1 - Q)) w)
    (hc : A.StronglyConnected) (hn : 2 ≤ (n : ℝ))
    (ha : 2 ≤ a) (had : a ≤ d) (hQ : Q ≤ 3)
    (hlarge : 40 ≤ (n : ℝ) ^ (d - Q))
    (hsmall : 64 * (A.rankR (powerBudget n a) - A.rankR (powerBudget n d)) ≤
      A.rankR (powerBudget n d) / 2) :
    (w.length : ℝ) ≤ 9 * (Real.log n / Real.log 2) * (n : ℝ) ^ a := by
  let p := (n : ℝ) ^ (1 - Q)
  let X := (n : ℝ) ^ a
  let Y := Real.log n / Real.log 2
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hp : 0 < p := Real.rpow_pos_of_pos hn0 _
  have hX : 0 < X := Real.rpow_pos_of_pos hn0 _
  have hY : 1 ≤ Y := by
    unfold Y
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) hn
  have hbase : 1 ≤ p * X := by
    unfold p X
    rw [← Real.rpow_add hn0]
    exact Real.one_le_rpow hn1 (by linarith)
  have hbase' : 1 ≤ Y * (p * X) := one_le_mul_of_one_le_of_one_le hY hbase
  have hprice : 20 * (Fintype.card (Fin n) : ℝ) ≤ p * powerBudget n d := by
    rw [Fintype.card_fin]
    exact power_budget_covers hn (by linarith) hlarge
  obtain ⟨i, hi, hsize⟩ := logarithmic_index hn
  have hi' : Fintype.card (Fin n) ≤ 2 ^ (2 ^ i) := by rwa [Fintype.card_fin]
  have hb := hopt.iterated_price_one hc.quadratic_comparison hp hprice
    (powerBudget_mono hn1 had) hsmall i hi'
  rw [Fintype.card_fin, Nat.cast_pow] at hb
  have hs : (powerBudget n a : ℝ) + (n : ℝ) ^ 2 ≤ 2 * X := by
    have he := Real.rpow_le_rpow_of_exponent_le hn1 ha
    rw [Real.rpow_two] at he
    unfold X
    linarith only [he, powerBudget_le (n := n) a]
  have hY0 : 0 ≤ Y := by linarith only [hY]
  have hl : 2 * p * (2 : ℝ) ^ i ≤ 2 * p * (2 * Y) :=
    mul_le_mul_of_nonneg_left hi (by positivity)
  have ht := mul_le_mul hl hs (by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ hp
  change p * w.length ≤ 2 * p * (2 : ℝ) ^ i * ((powerBudget n a : ℝ) + (n : ℝ) ^ 2) + 1 at hb
  change p * (w.length : ℝ) ≤ p * (9 * Y * X)
  linarith only [hb, ht, hbase']

theorem interior_rank {a Q d : ℝ} (hopt : A.PriceMinimizer ((n : ℝ) ^ (1 - Q)) w)
    (hn : 2 ≤ (n : ℝ)) (hd : 1 ≤ d) (hlarge : 40 ≤ (n : ℝ) ^ (d - Q)) :
    A.rankR (powerBudget n d) / n ≤ (A.rank w : ℝ) / n ∧
    (A.rank w : ℝ) / n ≤ A.rankR (powerBudget n a) / n + 1 / (n : ℝ) ^ (Q - a) := by
  have hn0 : 0 < (n : ℝ) := by linarith
  have hp : 0 < (n : ℝ) ^ (1 - Q) := by positivity
  constructor
  · apply div_le_div_of_nonneg_right _ hn0.le
    apply hopt.rankR_le_of_price_budget hp
    rw [Fintype.card_fin]
    exact le_trans (by linarith only [hn0]) (power_budget_covers hn hd hlarge)
  have hc := hopt.compare_minRank hp.le (powerBudget n a)
  have hu : (A.rank w : ℝ) ≤ A.rankR (powerBudget n a) +
      (n : ℝ) ^ (1 - Q) * (n : ℝ) ^ a :=
    ((le_add_of_nonneg_right (mul_nonneg hp.le (Nat.cast_nonneg _))).trans hc).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (powerBudget_le a) hp.le))
  apply (div_le_div_of_nonneg_right hu hn0.le).trans_eq
  rw [add_div, ← Real.rpow_add hn0, show 1 - Q + a = 1 - (Q - a) by ring,
    Real.rpow_sub hn0, Real.rpow_one]
  field_simp

end DFA.PriceMinimizer
