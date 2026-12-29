module

public import Cerny.RecordsProfile
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Part 1, R2. The terminal rank density

The limit of the fixed cubic fractions bounds every subcubic budget from
below. A cubic reset obstruction ζ implies that this limit is at least 2ζ.
No diagonal choice of words has been made here.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny

theorem cubicBudget_le (n j : ℕ) :
    (cubicBudget n j : ℝ) ≤ (n : ℝ) ^ 3 / (j + 1) := Nat.floor_le (by positivity)

theorem cubicBudget_div_le {n : ℕ} (hn : (0 : ℝ) < n) (j : ℕ) :
    (cubicBudget n j : ℝ) / (n : ℝ) ^ 3 ≤ 1 / ((j : ℝ) + 1) := by
  rw [div_le_iff₀ (by positivity)]
  apply (cubicBudget_le n j).trans_eq
  ring

namespace Sequence

universe u

variable {S : Sequence.{u}}

/-- A budget negligible compared with the cube of the current state count. -/
def Subcubic (S : Sequence.{u}) (t : ℕ → ℕ) : Prop :=
  Tendsto (fun i => (t i : ℝ) / (S.n i : ℝ) ^ 3) atTop (𝓝 0)

theorem Subcubic.eventually_le {t : ℕ → ℕ} (ht : S.Subcubic t) (j : ℕ) :
    ∀ᶠ i in atTop, t i ≤ cubicBudget (S.n i) j := by
  have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds hpos)] with i hi
  have hn := S.real_size_pos i
  apply Nat.le_floor
  have hle := ((div_lt_iff₀ (pow_pos hn 3)).mp hi).le
  exact hle.trans_eq (by ring)

theorem Subcubic.add {a b : ℕ → ℕ} (ha : S.Subcubic a) (hb : S.Subcubic b) :
    S.Subcubic (fun i => a i + b i) := by
  unfold Subcubic at *
  simpa only [Nat.cast_add, add_div, add_zero] using ha.add hb

theorem subcubic_square (S : Sequence.{u}) :
    S.Subcubic (fun i => S.n i ^ 2) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  apply (h.comp S.grows).congr'
  filter_upwards with i
  have hn := S.real_size_pos i
  change 1 / (S.n i : ℝ) = (↑(S.n i ^ 2) : ℝ) / (S.n i : ℝ) ^ 3
  rw [Nat.cast_pow]
  field_simp

theorem subcubic_power (S : Sequence.{u}) {p : ℝ} (hp : p < 3) :
    S.Subcubic (fun i => powerBudget (S.n i) p) := by
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hp)).comp S.size_tendsto
  have hinv : Tendsto (fun i => 1 / (S.n i : ℝ) ^ (3 - p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlim
  apply squeeze_zero (fun _ => by positivity) _ hinv
  intro i
  have hn := S.real_size_pos i
  have he : (S.n i : ℝ) ^ (3 - p) = (S.n i : ℝ) ^ 3 / (S.n i : ℝ) ^ p := by
    rw [Real.rpow_sub hn]
    norm_cast
  rw [he, one_div, inv_div]
  exact div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)

namespace RankProfile

variable (P : S.RankProfile)

theorem eventually_density_gt {t : ℕ → ℕ} (ht : S.Subcubic t) {a : ℝ}
    (ha : a < P.terminal) : ∀ᶠ i in atTop, a < S.density i (t i) := by
  obtain ⟨j, hj⟩ := (P.tendsto_terminal.eventually (lt_mem_nhds ha)).exists
  filter_upwards [ht.eventually_le j, (P.tendsto_cubic j).eventually
    (lt_mem_nhds hj)] with i hi hlim
  exact lt_of_lt_of_le hlim (S.density_antitone i hi)

theorem terminal_le_of_subcubic {t : ℕ → ℕ} {a : ℝ} (ht : S.Subcubic t)
    (ha : Tendsto (fun i => S.density i (t i)) atTop (𝓝 a)) :
    P.terminal ≤ a := by
  apply ciSup_le
  intro j
  apply le_of_tendsto_of_tendsto (P.tendsto_cubic j) ha
  filter_upwards [ht.eventually_le j] with i hi using S.density_antitone i hi

theorem terminal_le_power {p : ℚ} (hp : p < 3) : P.terminal ≤ P.power p :=
  P.terminal_le_of_subcubic (S.subcubic_power (p := p) (by exact_mod_cast hp))
    (P.tendsto_power p)

theorem terminal_ge_of_threshold {ζ : ℝ}
    (ht : ∀ᶠ i in atTop, (S.A i).Synchronizing ∧
      ζ * (S.n i : ℝ) ^ 3 ≤ ((S.A i).resetThreshold : ℝ)) :
    2 * ζ ≤ P.terminal := by
  have hlim : Tendsto (fun j : ℕ => 2 * ζ - 2 * (1 / ((j : ℝ) + 1))) atTop (𝓝 (2 * ζ)) := by
    simpa only [mul_zero, sub_zero] using ((tendsto_const_nhds (x := 2 * ζ)).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat))
  apply le_of_tendsto_of_tendsto' hlim P.tendsto_terminal
  intro j
  apply ge_of_tendsto (P.tendsto_cubic j)
  filter_upwards [ht] with i hi
  let H := cubicBudget (S.n i) j
  have hn := S.real_size_pos i
  have hq := (div_le_iff₀ (pow_pos hn 3)).mp (cubicBudget_div_le hn j)
  have hr := (S.A i).resetThreshold_minRank_real hi.1 H
  change 2 * ζ - 2 * (1 / ((j : ℝ) + 1)) ≤ ((S.A i).minRank H : ℝ) / S.n i
  rw [le_div_iff₀ hn]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn)
  change (H : ℝ) ≤ _ at hq
  linarith only [hi.2, hr, hq]

theorem terminal_pos (hb : S.RecordBounds) : 0 < P.terminal := by
  obtain ⟨ζ, _, hζ, _, he⟩ := hb
  exact lt_of_lt_of_le (show 0 < 2 * ζ by positivity)
    (P.terminal_ge_of_threshold (he.mono fun _ h => ⟨h.2.1, h.2.2.2⟩))

end RankProfile

end Sequence

end Cerny
