module

public import Cerny.Rates
public import Mathlib.Data.Fintype.Pi

/-!
# Interface between the phase argument and the final correction

This module contains definitions and elementary facts only.
The two reduction statements below are proof obligations.
-/

@[expose] public section

universe u

namespace DFA

variable {ι : Type u} {n : ℕ} (A : DFA ι (Fin n))

/-- Distinct state transformations with some representative within the budget. -/
noncomputable def shortMaps (T : ℕ) : Finset (Fin n → Fin n) := by
  classical
  exact Finset.univ.filter fun f => ∃ w : List ι, w.length ≤ T ∧ (fun x => A.evalFrom x w) = f

@[simp] theorem mem_shortMaps {T : ℕ} {f : Fin n → Fin n} :
    f ∈ A.shortMaps T ↔ ∃ w : List ι, w.length ≤ T ∧ (fun x => A.evalFrom x w) = f := by
  classical
  simp [shortMaps]

theorem shortMaps_nonempty (T : ℕ) : (A.shortMaps T).Nonempty :=
  ⟨_, A.mem_shortMaps.mpr ⟨[], Nat.zero_le _, rfl⟩⟩

/-- The phase bound with p₀ = 2 - 20θ and κ = θ/2. -/
def LowGrowthAt (θ : ℝ) : Prop :=
  Real.log ((A.shortMaps ⌊(n : ℝ) ^ (2 - 20 * θ)⌋₊).card : ℝ) ≤
    (n : ℝ) ^ (2 - 20 * θ - 1 - θ / 2)

/-- Conditions negating the priced conclusion at a single size and price. -/
structure PhaseInput (α β η P : ℝ) (w : List ι) : Prop where
  strong : A.StronglyConnected
  sync : A.Synchronizing
  classes : A.LargeCongruences β
  one_le : 1 ≤ P
  opt : A.PriceMinimizer (P / (n : ℝ) ^ 2) w
  dense : α * (n : ℝ) ≤ (A.rank w : ℝ)
  price_le : P ≤ (n : ℝ) ^ η
  cost_le : 1 + P * w.length / (n : ℝ) ^ 2 ≤ (n : ℝ) ^ η

end DFA

namespace Cerny

/-- Required conclusion of the terminal law, private tests and phase argument.
A lower cutoff on θ is chosen before η can be further reduced. -/
def PhaseBound : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β →
    ∃ θmin η₀ : ℝ, 0 < θmin ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P : ℝ) (w : List ι),
          A.PhaseInput α β η P w →
          ∃ θ : ℝ, θmin ≤ θ ∧ θ < 1 / 100000 ∧ A.LowGrowthAt θ

/-- Required conclusion of the correction argument, uniform in the range of θ. -/
def CorrectionBound : Prop :=
  ∀ α β θmin : ℝ, 0 < α → 0 < β → 0 < θmin →
    ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₁ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P : ℝ) (w : List ι),
          A.PhaseInput α β η P w →
          ∀ θ : ℝ, θmin ≤ θ → θ < 1 / 100000 → A.LowGrowthAt θ → False

/-- B.0. Combining the two quantitative assertions, with one common exponent.
No uniformity in a varying state density or varying class density is needed. -/
theorem pricedExclusion_of_phase_and_correction
    (phase : PhaseBound.{u}) (correction : CorrectionBound.{u}) : PricedExclusion.{u} := by
  intro α β hα hβ
  obtain ⟨θmin, η₀, hmin, h₀, hphase⟩ := phase α β hα hβ
  obtain ⟨η₁, h₁, hcorr⟩ := correction α β θmin hα hβ hmin
  let η := min η₀ η₁
  have hη : 0 < η := lt_min h₀ h₁
  obtain ⟨n₀, hs⟩ := hphase η hη (min_le_left _ _)
  obtain ⟨n₁, hc⟩ := hcorr η hη (min_le_right _ _)
  refine ⟨η, hη, max n₀ n₁, ?_⟩
  intro n hn ι inst A hstrong hsync hclasses P w hone hopt hdense
  refine or_iff_not_imp_left.mpr fun hp => lt_of_not_ge fun hw => ?_
  have hinput : A.PhaseInput α β η P w :=
    ⟨hstrong, hsync, hclasses, hone, hopt, hdense, le_of_not_gt hp, hw⟩
  obtain ⟨θ, ht, ht', hg⟩ := hs n (le_trans (le_max_left _ _) hn) ι A P w hinput
  exact hc n (le_trans (le_max_right _ _) hn) ι A P w hinput θ ht ht' hg

end Cerny
