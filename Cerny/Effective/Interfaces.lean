module

public import Cerny.Main
public import Cerny.Effective.Gauge

/-!
# Explicit forms of uniform lemmas

Explicit forms of O'Keefe's uniform lemmas. Each is a `Prop` with an absolute constant `K`,
proved as `∃ K, 0 < K ∧ X K` in `Cerny.Effective`. A modified copy in
`Cerny/Effective/Vendor/` that needs `X` takes `(h : X K)` as a hypothesis.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny

universe u

/-- `Cerny.Local.Drop` with `ρ = expo K α * expo K β` and threshold `big K ρ`. -/
def LocalDropExplicit (K : ℕ) : Prop :=
  ∀ α β : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 →
  ∀ n : ℕ, big K (expo K α * expo K β) ≤ n →
    ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
      A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
      ∀ s H : ℝ, (n : ℝ) ^ (2 - expo K α * expo K β) ≤ H → 0 ≤ s →
        s ≤ (n : ℝ) ^ (2 + expo K α * expo K β) →
        (2 + (n : ℝ) ^ (-(expo K α * expo K β))) * s ≤ H →
        α * (n : ℝ) ≤ (A.minRank ⌊H⌋₊ : ℝ) →
          (n : ℝ) ^ (expo K α * expo K β) <
            (A.minRank ⌊s⌋₊ : ℝ) - (A.minRank ⌊H⌋₊ : ℝ)

/-- `Cerny.Fan.eventually_fans` with `ξ = (αβτ/K)^K`, `r = K/α` and threshold `big K (αβτ/K)`. -/
def FansExplicit (K : ℕ) : Prop :=
  ∀ τ β α : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 → 0 < τ → τ ≤ 1 →
  ∀ n : ℕ, big K (α * β * τ / K) ≤ n →
    ∀ (ι : Type u) (A : DFA ι (Fin n)) (R : Finset (Fin n)),
      A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
      α * (n : ℝ) ≤ R.card → A.Protected R ⌊(n : ℝ) ^ (1 + τ)⌋₊ →
        (n : ℝ) ≤ R.card * (K / α) ∧ ∀ x y : Fin n, x ≠ y →
          A.FanAt x y R (Fan.size n ((α * β * τ / K) ^ K)) ⌊(n : ℝ) ^ (1 + τ)⌋₊

/-- `Cerny.FastPair.eventually_sparse` with `ξ = (αβη/K)^K` and threshold `big K (αβη/K)`. -/
def SparseExplicit (K : ℕ) : Prop :=
  ∀ η α β : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 → 0 < η → η ≤ 1 →
  ∀ n : ℕ, big K (α * β * η / K) ≤ n →
    ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (R : Finset (Fin n)),
      A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
      α * (n : ℝ) ≤ R.card →
      (∀ v : List ι, (R.card : ℝ) - (A.act R v).card ≤
        (n : ℝ) ^ (-2 + (α * β * η / K) ^ K) * v.length) →
        ∃ F : Stat.Draw ι, (∀ j : F.Ω, (F.word j).length ≤ powerBudget n (2 + η)) ∧
          SparseLaw A F.law F.word (powerBudget n ((α * β * η / K) ^ K))
            ((n : ℝ) ^ (-((α * β * η / K) ^ K)))

/-- `Cerny.FastPair.eventually_sparse` with an exponent linear in the length slack:
`ξ = η (αβ/K)^K`, threshold `big K (αβη/K)`. The first-plateau step of Case A needs the
sparse exponent linear in `η`. -/
def SparseExplicitLinear (K : ℕ) : Prop :=
  ∀ η α β : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 → 0 < η → η ≤ 1 →
  ∀ n : ℕ, big K (α * β * η / K) ≤ n →
    ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (R : Finset (Fin n)),
      A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
      α * (n : ℝ) ≤ R.card →
      (∀ v : List ι, (R.card : ℝ) - (A.act R v).card ≤
        (n : ℝ) ^ (-2 + η * (α * β / K) ^ K) * v.length) →
        ∃ F : Stat.Draw ι, (∀ j : F.Ω, (F.word j).length ≤ powerBudget n (2 + η)) ∧
          SparseLaw A F.law F.word (powerBudget n (η * (α * β / K) ^ K))
            ((n : ℝ) ^ (-(η * (α * β / K) ^ K)))

/-- `Cerny.Rowan.small_support` with `τ ≤ exp(-(Kk/(βξ))^K)` and threshold `big K (βξ/(Kk))`. -/
def SmallSupportExplicit (K : ℕ) : Prop :=
  ∀ (k : ℕ) (β ξ : ℝ), 1 ≤ k → 0 < β → β ≤ 1 → 0 < ξ → ξ ≤ 1 / 4 →
  ∀ τ : ℝ, 0 < τ → τ ≤ Real.exp (-((K * k / (β * ξ)) ^ K)) →
  ∀ n : ℕ, big K (β * ξ / (K * k)) ≤ n →
    ∀ {ι : Type u} [Finite ι] {A : DFA ι (Fin n)} {Y : Finset (Fin n)} {G : Stat.Draw ι}
      {B d Kt : ℕ} {ρ p : ℝ} {a w : List ι},
      Rowan.Setting A Y G B d ρ a w p k Kt β ξ τ →
        (∀ V : Finset (Fin n), Rowan.Recovery A Y V Kt → 10 * τ * n < V.card) ∧
        ∀ D : List ι, Rowan.Universal A D Kt →
          ((Y \ Rowan.possible Y (Rowan.Null A D)).card : ℝ) ≤
            2 * (Y.card * ρ + 4 * d)

end Cerny.Effective

end
