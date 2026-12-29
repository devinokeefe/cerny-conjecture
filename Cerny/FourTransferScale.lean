module

public import Cerny.FourTransferInput

/-! # Coupling (68)–(71). Margin interface -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan
open scoped Classical

universe u

variable {n B d t h T C k L r : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {a b v w : List ι} {α ρ D E F : ℝ} {G : Draw ι}
    {Y U X Z : Finset (Fin n)}

open Filter

def ScaledTransfer : Prop :=
  ∀ {ζ α : ℝ}, 0 < ζ → 100*ζ ≤ 1 → 0 < α →
    ∀ᶠ n : ℕ in atTop,
      ∀ {ι : Type u} {A : DFA ι (Fin n)} {B d t h : ℕ} {a b : List ι}
       {G : Draw ι} {ρ : ℝ},
       Route A (A.fullImage a) G B d ρ → α*n ≤ A.rank b →
       (d:ℝ) ≤ (n:ℝ)^(1-40*ζ) → ρ*n ≤ 1 →
       Short.PairChoice A b (n^2) (powerBudget n (1+ζ/2)) →
       B+t+a.length+powerBudget n (2-6*ζ) ≤ h →
       Real.log ((A.orderedReturns b h).card:ℝ) ≤ (n:ℝ)^(1-40*ζ) →
       (∀ v : List ι, v.length ≤ h →
         (↑(A.rank b - (A.act (A.fullImage b) (v++b)).card):ℝ) ≤ (n:ℝ)^(1-40*ζ)) →
       (∀ v : List ι, v.length ≤ powerBudget n (2-6*ζ) →
         (↑(A.rank a - (A.act (A.fullImage a) v).card):ℝ) ≤ (n:ℝ)^(1-4*ζ)) →
       Real.log ((A.orderedReturns a t).card:ℝ) ≤ (n:ℝ)^(1-ζ)

end Cerny.Four
