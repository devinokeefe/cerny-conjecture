module

public import Cerny.RowanInput
public import Cerny.SelectorTest

/-!
# Rowan. Terminal readings used by the common selector

The terminal test is evaluated with an independent instance of G.
The recovery property is needed only on rows pushed back into Y.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat

variable {ι : Type*} {n : ℕ}

/-- Terminal columns with a nonempty bounded fibre. -/
def live (A : DFA ι (Fin n)) (T : Finset (Fin n)) (v : List ι) (K : ℕ) :=
  T.filter fun y => y ∈ A.fullImage v ∧ (A.wordFibre v y).card ≤ K

/-- The number of retained terminal readings far from the reference mass. -/
def far (A : DFA ι (Fin n)) (T : Finset (Fin n)) (p : Fin n → ℝ)
    (b : ℝ) (k : ℕ) (v : List ι) : ℝ :=
  ((T.filter fun y => 1 / (4 * (k : ℝ)) ≤ |A.pushRow v p y / b - 1|).card : ℝ)

/-- Inputs to the selector game and the early stopping bound. -/
structure Readout (A : DFA ι (Fin n)) (Y V : Finset (Fin n))
    (p : Fin n → ℝ) (G : Draw ι) (w : List ι) (T : Finset (Fin n))
    (C B k K : ℕ) (α b p₀ ρ R : ℝ) : Prop where
  positive : 0 < α
  count : 1 ≤ k
  ratio : |b - (k : ℝ)| ≤ 1 / 10
  slope : 0 ≤ p₀
  error : 0 ≤ ρ
  constant : 1 ≤ R
  excess : Excess A p C b p₀ ρ
  tested : ∀ v : List ι, G.law.mean (fun i => far A T p b k (v ++ G.word i ++ w)) ≤
    R * (p₀ * (v.length + (C : ℝ)) + ρ)
  coverage : ∀ h : List ι, h.length ≤ B → ∀ i,
    α * n ≤ ((live A T (h ++ G.word i ++ w) K).card : ℝ)
  recovery : ∀ t : List ι, ∀ y ∈ A.fullImage t, (A.wordFibre t y).card ≤ K →
    ∀ r : Fin n → ℝ, (∀ v : List ι, A.pushRow (v ++ t) r y = 0) →
    ∀ a : List ι, A.fullImage a ⊆ Y → ∀ x ∈ Y, x ∉ V → A.pushRow a r x = 0

end Cerny.Rowan
