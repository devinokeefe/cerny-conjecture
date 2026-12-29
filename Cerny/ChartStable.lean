module

public import Cerny.ChartCompare
public import Cerny.ChartTime

/-!
# Case B, Part 6.3. A stable image after the mixer

The common protection horizon H can be larger than the selected
interval. A ratio x between the physical budgets gives rank loss at
most 221 n/x. The selected word is optimal through K, which also
covers the mixer and a final route.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {α : Type*} {n T H i : ℕ} (A : DFA α (Fin n))

structure StableImage (R : Finset (Fin n)) (T H : ℕ) (x : ℝ) where
  a : List α
  K : ℕ
  L : ℕ
  covers : T + n ≤ K
  margin : (K : ℝ) * x ≤ 2 * L
  room : K + 10 * L ≤ H
  len : a.length ≤ K
  minimal : A.rank a = A.minRank K
  dense : R.card ≤ A.rank a
  stable : ∀ v : List α, v.length ≤ 10 * L →
    ((A.fullImage a).card : ℝ) - (A.act (A.fullImage a) v).card ≤ 221 * n / x

variable {A} {R : Finset (Fin n)} {x u : ℝ}

theorem stableImage_of_interval
    (hc : A.WordComparison (T + n) (1 / 2)) (hp : A.Protected R H)
    (hu : 1 ≤ u) (hx : 22 ≤ x) (hxn : x ≤ n) (ht : T ≤ ⌊u⌋₊) (hn : n ≤ ⌊u⌋₊)
    (hh : ⌊u * x ^ 3⌋₊ ≤ H) (hi : 3 * (2 : ℝ) ^ i ≤ x) (hn' : n ≤ 2 ^ (2 ^ i))
    (hsmall : 64 * (A.rankR ⌊u⌋₊ - A.rankR ⌊u * x ^ 3⌋₊) ≤ A.rankR ⌊u * x ^ 3⌋₊ / 2) :
    Nonempty (StableImage A R T H x) := by
  let K := ⌊u * x⌋₊
  let L := ⌊u * x ^ 2⌋₊
  obtain ⟨htime, hroom, hpos, hmargin, hbound⟩ := chart_times hu hx hxn ht hn hi
  have hcov : T + n ≤ K := by
    have hmul := Nat.mul_le_mul_right (⌊u⌋₊ + (T + n)) (show 1 ≤ (2 : ℕ) ^ i from one_le_pow₀ (by decide))
    rw [one_mul] at hmul
    unfold K
    omega
  obtain ⟨a, ha, he⟩ := A.exists_minRank K
  have hfit : K + 10 * L ≤ H := hroom.trans hh
  have hr : R.card ≤ A.rank a := by
    rw [he]
    exact Nat.cast_le.mp (hp.le_rankR (s := K) (by omega))
  refine ⟨⟨a, K, L, hcov, hmargin, hfit, ha, he, hr, ?_⟩⟩
  intro v hv
  have hb := hc.stable_tail (i := i) hpos hsmall (by rwa [Fintype.card_fin]) htime
    (h := K + 10 * L) (Nat.le_add_right _ _) hroom
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hb
  exact (DFA.WordComparison.loss_of_tail (h := K + 10 * L) ha he v
    (Nat.add_le_add_left hv K)).trans (hb.trans hbound)

theorem stableImage_of_grid {p d δ : ℝ} {m : ℕ}
    (hc : A.WordComparison (T + n) (1 / 2))
    (hd : 0 ≤ d) (hp : 1 ≤ p) (ht : T ≤ powerBudget n p)
    (hR : A.Protected R (powerBudget n (grid p (3 * d) m)))
    (hr : δ * n ≤ (R.card : ℝ)) (hm : 128 ≤ (m : ℝ) * δ)
    (hx : 22 ≤ (n : ℝ) ^ d) (hxn : (n : ℝ) ^ d ≤ n)
    (hi : 3 * (2 : ℝ) ^ i ≤ (n : ℝ) ^ d) (hn' : n ≤ 2 ^ (2 ^ i)) :
    Nonempty (StableImage A R T (powerBudget n (grid p (3 * d) m)) ((n : ℝ) ^ d)) := by
  have hn : (1 : ℝ) ≤ n := by linarith
  have hn0 := zero_lt_one.trans_le hn
  have hstep : 0 ≤ 3 * d := by positivity
  obtain ⟨j, hj, hsmall⟩ := exists_grid_drop hr hm hstep hR
  let a := grid p (3 * d) j
  have ha : p ≤ a := le_add_of_nonneg_right (by positivity)
  have hu : (n : ℝ) ^ p ≤ (n : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le hn ha
  have hm' : a + 3 * d ≤ grid p (3 * d) m := by
    rw [show a + 3 * d = grid p (3 * d) (j + 1) from (grid_step _ _ _).symm]
    exact grid_mono _ hstep hj
  have hu' : (n : ℝ) ≤ (n : ℝ) ^ a :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hn (hp.trans ha))
  have he : (n : ℝ) ^ a * ((n : ℝ) ^ d) ^ 3 = (n : ℝ) ^ (a + 3 * d) := by
    rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0, Nat.cast_ofNat, mul_comm d]
  apply stableImage_of_interval (u := (n : ℝ) ^ a) hc hR (hn.trans hu') hx hxn
    (ht.trans (Nat.floor_mono hu)) (Nat.le_floor hu') _ hi hn'
  · rw [he]
    exact hsmall
  rw [he]
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn hm')

end Cerny.Chart
