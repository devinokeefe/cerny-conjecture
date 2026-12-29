module

public import Cerny.PhaseStatFamily
public import Cerny.PhaseStatFixed

/-!
# S2. Extraction of a statistical profile

The sequence of full charts is fixed before taking this subsequence.
Only cubic cutoffs are used for the statistical program.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny.Stat.Family

universe u

attribute [local instance] Sequence.finite

variable {S : Sequence.{u}} {α δ x : ℝ} (F : Family S α δ x)

def fraction (i t : ℕ) : ℝ := (F.chart i).f.program.game.r t / (S.n i : ℝ)

theorem fraction_pos (i t : ℕ) : 0 < F.fraction i t :=
  div_pos ((F.chart i).f.program.game.pos t) (S.real_size_pos i)

theorem fraction_le_one (i t : ℕ) : F.fraction i t ≤ 1 :=
  (div_le_one (S.real_size_pos i)).mpr (Program.Optimal.rank_le_states _ t)

theorem fraction_antitone (i : ℕ) : Antitone (F.fraction i) := by
  intro s t hst
  exact div_le_div_of_nonneg_right ((F.chart i).f.program.game.antitone hst) (Nat.cast_nonneg _)

structure Profile where
  cubic : ℕ → ℝ
  tendsto_cubic : ∀ j : ℕ,
    Tendsto (fun i => F.fraction i (cubicBudget (S.n i) j)) atTop (𝓝 (cubic j))

/-- S2.23. All statistical cubic densities on a common subsequence. -/
theorem exists_profile :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ, Nonempty (F.subseq φ hφ).Profile := by
  let u (i j : ℕ) := F.fraction i (cubicBudget (S.n i) j)
  have hu (i : ℕ) : u i ∈ Set.Icc (0 : ℕ → ℝ) 1 :=
    ⟨fun _ => (F.fraction_pos i _).le, fun _ => F.fraction_le_one i _⟩
  obtain ⟨a, _, φ, hφ, ha⟩ := isCompact_Icc.tendsto_subseq hu
  exact ⟨φ, hφ, ⟨⟨a, fun j => tendsto_pi_nhds.mp ha j⟩⟩⟩

namespace Profile

variable {F} (P : F.Profile)

theorem cubic_mono : Monotone P.cubic := by
  intro j k hjk
  apply le_of_tendsto_of_tendsto' (P.tendsto_cubic j) (P.tendsto_cubic k)
  intro i
  exact F.fraction_antitone i (cubicBudget_antitone _ hjk)

theorem cubic_le_one (j : ℕ) : P.cubic j ≤ 1 :=
  le_of_tendsto (P.tendsto_cubic j) (Eventually.of_forall fun i => F.fraction_le_one i _)

def terminal : ℝ := ⨆ j, P.cubic j

theorem cubic_bdd : BddAbove (Set.range P.cubic) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact P.cubic_le_one j

theorem cubic_le_terminal (j : ℕ) : P.cubic j ≤ P.terminal := le_ciSup P.cubic_bdd j

theorem terminal_le_one : P.terminal ≤ 1 := ciSup_le P.cubic_le_one

theorem tendsto_terminal : Tendsto P.cubic atTop (𝓝 P.terminal) :=
  tendsto_atTop_ciSup P.cubic_mono P.cubic_bdd

theorem eventually_density_gt {t : ℕ → ℕ} (ht : S.Subcubic t) {a : ℝ}
    (ha : a < P.terminal) : ∀ᶠ i in atTop, a < F.fraction i (t i) := by
  obtain ⟨j, hj⟩ := (P.tendsto_terminal.eventually (lt_mem_nhds ha)).exists
  filter_upwards [ht.eventually_le j, (P.tendsto_cubic j).eventually
    (lt_mem_nhds hj)] with i hi hlim
  exact lt_of_lt_of_le hlim (F.fraction_antitone i hi)

theorem terminal_le_of_subcubic {t : ℕ → ℕ} {a : ℝ} (ht : S.Subcubic t)
    (ha : Tendsto (fun i => F.fraction i (t i)) atTop (𝓝 a)) :
    P.terminal ≤ a := by
  apply ciSup_le
  intro j
  apply le_of_tendsto_of_tendsto (P.tendsto_cubic j) ha
  filter_upwards [ht.eventually_le j] with i hi using F.fraction_antitone i hi

end Profile

end Cerny.Stat.Family
