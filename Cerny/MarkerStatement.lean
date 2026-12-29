module

public import Cerny.MarkerMetric

/-! # G. The bound required on small cells -/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Stat Finset Filter

universe u v

def Growth (s a g δ β ξ : ℝ) : Prop :=
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {ι : Type u} {σ : Type v} (A : DFA ι (Fin n)) (Y : Finset (Fin n))
      (L R : Draw ι) (b : List ι) (P : Fin n → σ) (U : Finset (Fin n)),
    A.LargeCongruences β → Y = A.fullImage b →
    (∀ j, ((Y.card - (A.act Y (R.word j ++ b)).card : ℕ) : ℝ) ≤ (n:ℝ)^(1-ξ)) →
    (∀ x y, x ≠ y → ∀ w : List ι, w.length ≤ n →
      (n:ℝ)^(-a) < freq A Y L x y → A.evalFrom x w ≠ A.evalFrom y w) →
    (∀ x y, ∀ w : List ι, w.length ≤ n →
      freq A Y L x y * (dist A P R b (A.evalFrom x w) (A.evalFrom y w) -
        dist A P R b x y) ≤ (n:ℝ)^(-a)) →
    (n:ℝ)^s / 8 ≤ U.card →
    (∀ x ∈ U, δ ≤ freq A Y L x x) →
    (∀ x ∈ U, ∀ y ∈ U, dist A P R b x y ≤ (n:ℝ)^(-a)) →
    ((small Y P (powerBudget n g)).card : ℝ) ≤ (n:ℝ)^(1-τ)

end Cerny.Marker
