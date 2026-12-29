module

public import Cerny.ChartGrid
public import Cerny.RecordsPowers

/-!
# Case B, Part 6.3. A stable minimizing image on a power interval

Apply Part 1.5 to the one small-drop interval. An additive one in
the rank bound suffices since only a power saving relative to n
will be used.
-/

@[expose] public section

namespace DFA.WordComparison

open Cerny.RankGrowth

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] {A : DFA α σ}
    {L₀ s H K h i : ℕ}

/-- Bound the entire rank drop between K and h, once K is beyond
the last iterate and h is still in the original interval. -/
theorem stable_tail (hc : A.WordComparison L₀ (1 / 2)) (hH : 0 < H)
    (hsmall : 64 * (A.rankR s - A.rankR H) ≤ A.rankR H / 2)
    (hi : Fintype.card σ ≤ 2 ^ (2 ^ i))
    (ht : 2 ^ i * (s + L₀) ≤ K) (hK : K ≤ h) (hh : h ≤ H) :
    A.rankR K - A.rankR h ≤ 1 + 10 * Fintype.card σ * h / (H : ℝ) := by
  let U := A.rankR H / 2
  let D := A.rankR s - A.rankR H
  have hu : 0 < U := half_pos (A.rankR_pos H)
  have htime : time L₀ s i ≤ K := by rw [time_formula]; omega
  have hs := (le_time L₀ s i).trans (htime.trans (hK.trans hh))
  have hd : 0 ≤ D := sub_nonneg.mpr (A.rankR_antitone hs)
  have hratio : 8 * D / U ≤ 1 / 2 := by
    rw [div_le_iff₀ hu]
    change 64 * D ≤ U at hsmall
    linarith only [hsmall, hu]
  have hb := hc.rank_iteration hH (U := U) (D := D) rfl rfl hsmall i h
    (htime.trans hK) hh
  apply (sub_le_sub (A.rankR_antitone htime) le_rfl).trans
  apply hb.trans
  apply add_le_add
  · have hpow := pow_le_pow_left₀ (by positivity) hratio (2 ^ i)
    apply (mul_le_mul_of_nonneg_left hpow (show 0 ≤ U / 8 by positivity)).trans
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
    have hcast : (Fintype.card σ : ℝ) ≤ (2 : ℝ) ^ (2 ^ i) := by exact_mod_cast hi
    unfold U
    linarith only [hcast, A.rankR_le_card H, A.rankR_pos H]
  have hD : D ≤ Fintype.card σ :=
    (sub_le_self _ (A.rankR_pos H).le).trans (A.rankR_le_card s)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num)) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem loss_of_tail {a : List α} (ha : a.length ≤ K) (he : A.rank a = A.minRank K)
    (v : List α) (hv : K + v.length ≤ h) :
    ((A.fullImage a).card : ℝ) - (A.act (A.fullImage a) v).card ≤
      A.rankR K - A.rankR h := by
  rw [← fullImage_append]
  change (A.rank a : ℝ) - A.rank (a ++ v) ≤ _
  rw [he]
  exact sub_le_sub le_rfl (Nat.cast_le.mpr (A.minRank_le (by rw [List.length_append]; omega)))

end DFA.WordComparison
