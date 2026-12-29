module

public import Cerny.Records
public import Cerny.RecordsIteration
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Part 1, R2–R3. Simultaneous rank profiles

One and the same subsequence supplies all rational power budgets and
all cubic budgets n³/(j+1). The statement only asserts convergence at
these budgets. Squeezing at other exponents is a separate step.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny

universe u

def powerBudget (n : ℕ) (p : ℝ) : ℕ := ⌊(n : ℝ) ^ p⌋₊

def cubicBudget (n j : ℕ) : ℕ := ⌊(n : ℝ) ^ 3 / ((j : ℝ) + 1)⌋₊

theorem cubicBudget_antitone (n : ℕ) : Antitone (cubicBudget n) := by
  intro j k hjk
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (add_le_add (Nat.cast_le.mpr hjk) le_rfl)

namespace Sequence

variable (S : Sequence.{u})

def subseq (φ : ℕ → ℕ) (hφ : StrictMono φ) : Sequence.{u} where
  n i := S.n (φ i)
  Letter i := S.Letter (φ i)
  finite i := S.finite (φ i)
  A i := S.A (φ i)
  grows := S.grows.comp hφ.tendsto_atTop

theorem RecordBounds.subseq {S : Sequence.{u}} (hb : S.RecordBounds)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : (S.subseq φ hφ).RecordBounds := by
  obtain ⟨ζ, β, hζ, hβ, he⟩ := hb
  exact ⟨ζ, β, hζ, hβ, hφ.tendsto_atTop.eventually he⟩

def density (i t : ℕ) : ℝ := (S.A i).rankR t / S.n i

theorem size_pos (i : ℕ) : 0 < S.n i := by
  simpa only [Fintype.card_fin] using (S.A i).card_pos

theorem real_size_pos (i : ℕ) : (0 : ℝ) < S.n i :=
  Nat.cast_pos.mpr (S.size_pos i)

theorem real_size_one (i : ℕ) : (1 : ℝ) ≤ S.n i := by
  exact_mod_cast S.size_pos i

theorem size_tendsto : Tendsto (fun i => (S.n i : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp S.grows

theorem density_pos (i t : ℕ) : 0 < S.density i t :=
  div_pos ((S.A i).rankR_pos t) (S.real_size_pos i)

theorem density_le_one (i t : ℕ) : S.density i t ≤ 1 := by
  apply (div_le_one (S.real_size_pos i)).mpr
  simpa only [Fintype.card_fin] using (S.A i).rankR_le_card t

theorem density_antitone (i : ℕ) : Antitone (S.density i) := by
  intro t v h
  exact div_le_div_of_nonneg_right ((S.A i).rankR_antitone h) (Nat.cast_nonneg _)

structure RankProfile where
  power : ℚ → ℝ
  cubic : ℕ → ℝ
  tendsto_power : ∀ p : ℚ,
    Tendsto (fun i => S.density i (powerBudget (S.n i) p)) atTop (𝓝 (power p))
  tendsto_cubic : ∀ j : ℕ,
    Tendsto (fun i => S.density i (cubicBudget (S.n i) j)) atTop (𝓝 (cubic j))

theorem exists_rank_profile :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ, Nonempty (S.subseq φ hφ).RankProfile := by
  let budget (i : ℕ) : ℚ ⊕ ℕ → ℕ :=
    Sum.elim (fun q => powerBudget (S.n i) q) (fun j => cubicBudget (S.n i) j)
  let x (i : ℕ) (b : ℚ ⊕ ℕ) := S.density i (budget i b)
  have hx (i : ℕ) : x i ∈ Set.Icc (0 : ℚ ⊕ ℕ → ℝ) 1 :=
    ⟨fun b => (S.density_pos i _).le, fun b => S.density_le_one i _⟩
  obtain ⟨a, _, φ, hφ, ha⟩ := isCompact_Icc.tendsto_subseq hx
  exact ⟨φ, hφ, ⟨⟨fun p => a (.inl p), fun j => a (.inr j),
    fun p => tendsto_pi_nhds.mp ha (.inl p), fun j => tendsto_pi_nhds.mp ha (.inr j)⟩⟩⟩

namespace RankProfile

variable {S} (P : S.RankProfile)

theorem power_antitone : Antitone P.power := by
  intro p q hpq
  apply le_of_tendsto_of_tendsto' (P.tendsto_power q) (P.tendsto_power p)
  intro i
  exact S.density_antitone i (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (S.real_size_one i) (by exact_mod_cast hpq)))

theorem power_le_one (p : ℚ) : P.power p ≤ 1 :=
  le_of_tendsto (P.tendsto_power p) (Eventually.of_forall fun i => S.density_le_one i _)

theorem cubic_mono : Monotone P.cubic := by
  intro j k hjk
  apply le_of_tendsto_of_tendsto' (P.tendsto_cubic j) (P.tendsto_cubic k)
  intro i
  exact S.density_antitone i (cubicBudget_antitone _ hjk)

theorem cubic_le_one (j : ℕ) : P.cubic j ≤ 1 :=
  le_of_tendsto (P.tendsto_cubic j) (Eventually.of_forall fun i => S.density_le_one i _)

def terminal : ℝ := ⨆ j, P.cubic j

theorem cubic_bdd : BddAbove (Set.range P.cubic) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact P.cubic_le_one j

theorem cubic_le_terminal (j : ℕ) : P.cubic j ≤ P.terminal := le_ciSup P.cubic_bdd j

theorem terminal_le_one : P.terminal ≤ 1 := ciSup_le P.cubic_le_one

theorem tendsto_terminal : Tendsto P.cubic atTop (𝓝 P.terminal) :=
  tendsto_atTop_ciSup P.cubic_mono P.cubic_bdd

end RankProfile

end Sequence

theorem exists_profile_of_not_uniform (h : ¬ UniformSubcubic.{u}) :
    ∃ S : Sequence.{u}, S.RecordBounds ∧ Nonempty S.RankProfile := by
  obtain ⟨S, hb⟩ := record_bounds_of_not_uniform h
  obtain ⟨φ, hφ, hp⟩ := S.exists_rank_profile
  exact ⟨_, hb.subseq hφ, hp⟩

end Cerny
