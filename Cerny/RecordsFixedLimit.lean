module

public import Cerny.RecordsFixed
public import Mathlib.Tactic.Choose

/-!
# Part 1, R2. A fixed price at the terminal density

Fix one coarse denominator j+1 after taking the profile limits. Compare the
same price minimizers against each fixed finer denominator m+1 and every
fixed iteration count. Taking the limits in that order proves subcubic
length. These minimizing words themselves realize the terminal density,
so a separate diagonal choice of auxiliary words is unnecessary.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny.Sequence.RankProfile

universe u

variable {S : Sequence.{u}} (P : S.RankProfile)

theorem eventually_small_gap {j : ℕ}
    (hj : 128 * (P.terminal - P.cubic j) < P.cubic j) (m : ℕ) :
    ∀ᶠ i in atTop, 64 * ((S.A i).rankR (cubicBudget (S.n i) m) -
      (S.A i).rankR (cubicBudget (S.n i) j)) ≤
      (S.A i).rankR (cubicBudget (S.n i) j) / 2 := by
  have hlt : 128 * (P.cubic m - P.cubic j) < P.cubic j := by
    linarith only [hj, P.cubic_le_terminal m]
  have hlim := ((P.tendsto_cubic m).sub (P.tendsto_cubic j)).const_mul 128
  filter_upwards [hlim.eventually_lt (P.tendsto_cubic j) hlt] with i hi
  change 128 * (S.density i (cubicBudget (S.n i) m) -
      S.density i (cubicBudget (S.n i) j)) < S.density i (cubicBudget (S.n i) j) at hi
  unfold density at hi
  rw [← sub_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right (S.real_size_pos i)] at hi
  linarith only [hi]

theorem fixed_subcubic {j : ℕ} (hb : S.RecordBounds)
    (hj : 128 * (P.terminal - P.cubic j) < P.cubic j)
    {w : (i : ℕ) → List (S.Letter i)}
    (hw : ∀ i, (S.A i).PriceMinimizer (fixedMultiplier j / (S.n i : ℝ) ^ 2) (w i)) :
    S.Subcubic (fun i => (w i).length) := by
  obtain ⟨_, _, _, _, hrec⟩ := hb
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i => ha.trans_le (by positivity)
  intro b hb'
  have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (2 ^ k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))
  obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds hb')).exists
  let B : ℝ := (1 / 2) ^ (2 ^ k)
  have hB : B < b := hk
  let C : ℝ := 2 * (2 : ℝ) ^ k
  have hlim : Tendsto (fun m : ℕ => C * (1 / ((m : ℝ) + 1)) + B) atTop (𝓝 B) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).add_const B
  obtain ⟨m, hm, hmb⟩ := ((eventually_ge_atTop j).and (hlim.eventually (gt_mem_nhds hB))).exists
  have hlim' : Tendsto (fun i => C * (1 / ((m : ℝ) + 1) + 1 / (S.n i : ℝ)) + B)
      atTop (𝓝 (C * (1 / ((m : ℝ) + 1)) + B)) := by
    have hz : Tendsto (fun i => 1 / (S.n i : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp S.grows
    simpa using ((hz.const_add (1 / ((m : ℝ) + 1))).const_mul C).add_const B
  filter_upwards [hrec, P.eventually_small_gap hj m,
    S.grows.eventually (eventually_ge_atTop (2 * (j + 1))),
    hlim'.eventually (gt_mem_nhds hmb)] with i hr hgap hn hlt
  exact lt_of_le_of_lt (DFA.PriceMinimizer.fixed_length_bound hr.1 (hw i)
    (one_le_fixedMultiplier j) (fixed_price_covers hn) (cubicBudget_antitone _ hm) hgap k) hlt

theorem fixed_density {C : ℝ} (hC : 1 ≤ C)
    {w : (i : ℕ) → List (S.Letter i)}
    (hw : ∀ i, (S.A i).PriceMinimizer (C / (S.n i : ℝ) ^ 2) (w i))
    (ht : S.Subcubic (fun i => (w i).length)) :
    Tendsto (fun i => ((S.A i).rank (w i) : ℝ) / S.n i) atTop (𝓝 P.terminal) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [P.eventually_density_gt ht ha] with i hi
    exact hi.trans_le (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((S.A i).minRank_le le_rfl)) (Nat.cast_nonneg _))
  intro b hb
  have hlim : Tendsto (fun m : ℕ => P.terminal + C * (1 / ((m : ℝ) + 1))) atTop
      (𝓝 P.terminal) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).const_add
      P.terminal
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hb)).exists
  have hlt : P.cubic m + C * (1 / ((m : ℝ) + 1)) < b :=
    lt_of_le_of_lt (add_le_add (P.cubic_le_terminal m) le_rfl) hm
  have hlim' := (P.tendsto_cubic m).add_const (C * (1 / ((m : ℝ) + 1)))
  filter_upwards [hlim'.eventually (gt_mem_nhds hlt)] with i hi
  exact lt_of_le_of_lt ((hw i).fixed_rank_bound hC m) hi

/-- The minimizing sequence realizes the least limiting density attainable
at subcubic cost. Both convergence assertions use the same words. -/
theorem exists_fixed_price (hb : S.RecordBounds) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ w : (i : ℕ) → List (S.Letter i),
      (∀ i, (S.A i).PriceMinimizer (C / (S.n i : ℝ) ^ 2) (w i)) ∧
      S.Subcubic (fun i => (w i).length) ∧
      Tendsto (fun i => ((S.A i).rank (w i) : ℝ) / S.n i) atTop (𝓝 P.terminal) := by
  have hpos := P.terminal_pos hb
  have hlt : 128 / 129 * P.terminal < P.terminal := by linarith
  obtain ⟨j, hj⟩ := (P.tendsto_terminal.eventually (lt_mem_nhds hlt)).exists
  have hj' : 128 * (P.terminal - P.cubic j) < P.cubic j := by linarith only [hj]
  have hC := one_le_fixedMultiplier j
  have he (i : ℕ) : ∃ w, (S.A i).PriceMinimizer (fixedMultiplier j / (S.n i : ℝ) ^ 2) w :=
    (S.A i).exists_priceMinimizer (div_nonneg (by linarith only [hC]) (sq_nonneg _))
  choose w hw using he
  have hsub := P.fixed_subcubic hb hj' hw
  exact ⟨_, hC, w, hw, hsub, P.fixed_density hC hw hsub⟩

end Cerny.Sequence.RankProfile
