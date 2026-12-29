module

public import Cerny.PhaseSetup

/-!
# Part 9. Local comparisons and the rank-drop statement

The first local comparison controls appending a bounded-cost word.
The second controls prepending words costing at most one. The surplus
U bounds the total rank deficit on the same local window. This last
bound is available when comparing a truncated minimizer to the minimum
rank through its truncation horizon.
-/

@[expose] public section

noncomputable section

universe u

namespace DFA

variable {n : ℕ} {ι : Type u} (A : DFA ι (Fin n))

structure LocalInput (α β η P U : ℝ) (w : List ι) : Prop where
  strong : A.StronglyConnected
  sync : A.Synchronizing
  classes : A.LargeCongruences β
  one_le : 1 ≤ P
  dense : α * n ≤ (A.rank w : ℝ)
  price_le : P ≤ (n : ℝ) ^ η
  nonneg : 0 ≤ U
  budget : 2 + (U + P / (n : ℝ) ^ 2 * w.length) ≤ (n : ℝ) ^ η
  loss : ∀ v : List ι,
    P / (n : ℝ) ^ 2 * v.length ≤ U + P / (n : ℝ) ^ 2 * w.length + 4 →
    (A.rank w : ℝ) - A.rank (w ++ v) ≤ P / (n : ℝ) ^ 2 * v.length
  prepend : ∀ v : List ι, P / (n : ℝ) ^ 2 * v.length ≤ 1 →
    (A.rank w : ℝ) - A.rank (v ++ w) ≤ P / (n : ℝ) ^ 2 * v.length
  surplus : ∀ v : List ι,
    P / (n : ℝ) ^ 2 * v.length ≤ U + P / (n : ℝ) ^ 2 * w.length + 4 →
    (A.rank w : ℝ) - A.rank (w ++ v) ≤ U

end DFA

namespace Cerny.Local

open Filter

def Phase : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β →
    ∃ θmin η₀ : ℝ, 0 < θmin ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n))
        (P U : ℝ) (w : List ι), A.LocalInput α β η P U w →
        ∃ θ : ℝ, θmin ≤ θ ∧ θ < 1 / 100000 ∧ A.LowGrowthAt θ

def Correction : Prop :=
  ∀ α β θmin : ℝ, 0 < α → 0 < β → 0 < θmin → θmin ≤ 1 / 100000 →
    ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₁ →
      ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n))
        (P U : ℝ) (w : List ι), A.LocalInput α β η P U w →
        ∀ θ : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ → False

def Exclusion : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β →
    ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n))
        (P U : ℝ) (w : List ι), A.LocalInput α β η P U w → False

def Drop : Prop :=
  ∀ α β : ℝ, 0 < α → 0 < β →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
        A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
        ∀ s H : ℝ, (n : ℝ) ^ (2 - ρ) ≤ H → 0 ≤ s → s ≤ (n : ℝ) ^ (2 + ρ) →
          (2 + (n : ℝ) ^ (-ρ)) * s ≤ H → α * n ≤ (A.minRank ⌊H⌋₊ : ℝ) →
          (n : ℝ) ^ ρ < (A.minRank ⌊s⌋₊ : ℝ) - A.minRank ⌊H⌋₊

theorem exclusion_of_bounds (a : Phase.{u}) (b : Correction.{u}) : Exclusion.{u} := by
  intro α β hα hβ
  obtain ⟨θmin, η₀, ht, h₀, hph⟩ := a α β hα hβ
  obtain ⟨η₁, h₁, hco⟩ := b α β (min θmin (1 / 100000)) hα hβ (by positivity) (min_le_right _ _)
  let η := min η₀ η₁
  have he : 0 < η := lt_min h₀ h₁
  refine ⟨η, he, ?_⟩
  filter_upwards [hph η he (min_le_left _ _), hco η he (min_le_right _ _)] with n ha hb
  intro ι _ A P U w h
  obtain ⟨θ, ht, ht', hg⟩ := ha ι A P U w h
  exact hb ι A P U w h θ ((min_le_left _ _).trans ht) ht'.le hg

end Cerny.Local
