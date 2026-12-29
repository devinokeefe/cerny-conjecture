module

public import Cerny.PhaseStatProfile
public import Cerny.PhaseStatDomination

/-!
# S2. Uniform charge control at a single fixed multiplier

Choose one coarse denominator j first. For any desired tolerance,
choose the iteration depth k and then the finer denominator m.
The access overhead divided by n³ tends to zero for every fixed k.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Cerny.Stat.Family.Profile

universe u

attribute [local instance] Sequence.finite

variable {S : Sequence.{u}} {α δ x : ℝ} {F : Family S α δ x} (P : F.Profile)

theorem eventually_small_gap {j : ℕ}
    (hj : 128 * (P.terminal - P.cubic j) < P.cubic j) (m : ℕ) :
    ∀ᶠ i in atTop, 64 * ((F.chart i).f.program.game.r (cubicBudget (S.n i) m) -
      (F.chart i).f.program.game.r (cubicBudget (S.n i) j)) ≤
      (F.chart i).f.program.game.r (cubicBudget (S.n i) j) / 2 := by
  have hlt : 128 * (P.cubic m - P.cubic j) < P.cubic j := by
    linarith only [hj, P.cubic_le_terminal m]
  have hlim := ((P.tendsto_cubic m).sub (P.tendsto_cubic j)).const_mul 128
  filter_upwards [hlim.eventually_lt (P.tendsto_cubic j) hlt] with i hi
  change 128 * (F.fraction i (cubicBudget (S.n i) m) -
      F.fraction i (cubicBudget (S.n i) j)) < F.fraction i (cubicBudget (S.n i) j) at hi
  unfold fraction at hi
  rw [← sub_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right (S.real_size_pos i)] at hi
  linarith only [hi]

/-- S2.25. The optimizing charge is subcubic. -/
theorem fixed_subcubic {j : ℕ} 
    (hj : 128 * (P.terminal - P.cubic j) < P.cubic j)
    {w : (i : ℕ) → List (List (S.Letter i))}
    (hw : ∀ i, (F.chart i).f.program.Optimal (fixedMultiplier j / (S.n i : ℝ) ^ 2) (w i)) :
    S.Subcubic (fun i => charge (F.chart i).b (w i)) := by
  obtain ⟨_, _, _, _, hrec⟩ := F.bounds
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
  have hlim' : Tendsto (fun i => C * (1 / ((m : ℝ) + 1) + (↑(4 * (F.chart i).b) : ℝ) / (S.n i : ℝ) ^ 3) + B)
      atTop (𝓝 (C * (1 / ((m : ℝ) + 1)) + B)) := by
    have hz : Tendsto (fun i => (↑(4 * (F.chart i).b) : ℝ) / (S.n i : ℝ) ^ 3)
        atTop (𝓝 0) := by
      have h := F.cost
      unfold Sequence.Subcubic at h
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_zero] using h.const_mul 4
    simpa using ((hz.const_add (1 / ((m : ℝ) + 1))).const_mul C).add_const B
  filter_upwards [hrec, P.eventually_small_gap hj m,
    S.grows.eventually (eventually_ge_atTop (2 * (j + 1))),
    hlim'.eventually (gt_mem_nhds hmb)] with i hr hgap hn hlt
  exact lt_of_le_of_lt (Program.Optimal.fixed_length_bound
    ((F.chart i).f.comparison hr.1 (by omega)) (hw i)
    (one_le_fixedMultiplier j) (fixed_price_covers hn) (cubicBudget_antitone _ hm) hgap k) hlt

theorem fixed_density {C : ℝ} (hC : 1 ≤ C)
    {w : (i : ℕ) → List (List (S.Letter i))}
    (hw : ∀ i, (F.chart i).f.program.Optimal (C / (S.n i : ℝ) ^ 2) (w i))
    (ht : S.Subcubic (fun i => charge (F.chart i).b (w i))) :
    Tendsto (fun i => (F.chart i).f.program.rank (w i) / S.n i) atTop (𝓝 P.terminal) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [P.eventually_density_gt ht ha] with i hi
    exact hi.trans_le (div_le_div_of_nonneg_right
      ((F.chart i).f.program.minimum_le (hw i).allows le_rfl) (Nat.cast_nonneg _))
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

end Cerny.Stat.Family.Profile
