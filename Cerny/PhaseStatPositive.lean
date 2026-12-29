module

public import Cerny.PhaseStatProfile
public import Cerny.RecordsFlat

/-!
# S2. Positivity of the statistical endpoint

The physical representative of a command list starts with the chart
word. Its cost is included explicitly in the lower rank estimate.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Cerny.Stat

universe u

theorem Window.rank_floor {ι : Type u} [Finite ι] {n : ℕ} {A : DFA ι (Fin n)}
    {α δ : ℝ} (w : Window A α δ) (t : ℕ) :
    A.rankR (w.b + t) ≤ w.f.program.game.r t := by
  let M := w.f.program
  let S := M.best t
  let X := run M.G S
  change A.rankR _ ≤ X.law.mean (fun i => (A.act (A.fullImage w.B) (X.word i)).card)
  apply X.law.le_mean
  intro i
  rw [← A.fullImage_append]
  apply Nat.cast_le.mpr
  apply A.minRank_le
  rw [List.length_append]
  exact Nat.add_le_add w.f.selector_length ((M.run_length S i).trans (M.best_cost t))

namespace Family.Profile

attribute [local instance] Sequence.finite

variable {S : Sequence.{u}} {α δ x : ℝ} {F : Family S α δ x} (P : F.Profile)

/-- S2.24. A single sufficiently late cubic denominator suffices. -/
theorem terminal_pos : 0 < P.terminal := by
  obtain ⟨ζ, _, hζ, _, he⟩ := F.bounds
  have hz : Tendsto (fun j : ℕ => 4 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
  obtain ⟨j, hj⟩ := (hz.eventually (gt_mem_nhds hζ)).exists
  change 4 * (1 / ((j : ℝ) + 1)) < ζ at hj
  apply hζ.trans_le
  apply le_trans _ (P.cubic_le_terminal j)
  apply ge_of_tendsto (P.tendsto_cubic j)
  filter_upwards [he, F.cost.eventually_le j] with i hi hb
  let t := cubicBudget (S.n i) j
  have hn := S.real_size_pos i
  have h4 : 4 * (t : ℝ) ≤ ζ * (S.n i : ℝ) ^ 3 := by
    apply (div_le_iff₀ (pow_pos hn 3)).mp
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (cubicBudget_div_le hn j) (by norm_num)).trans hj.le
  have h2 : 2 * (↑((F.chart i).b + t) : ℝ) ≤ ζ * (S.n i : ℝ) ^ 3 := by
    rw [Nat.cast_add]
    have hb' : ((F.chart i).b : ℝ) ≤ t := Nat.cast_le.mpr hb
    linarith only [hb', h4]
  exact (le_div_iff₀ hn).mpr (((S.A i).rankR_ge_of_budget hi.2.1 hi.2.2.2 h2).trans
    ((F.chart i).rank_floor t))

end Family.Profile

end Cerny.Stat
