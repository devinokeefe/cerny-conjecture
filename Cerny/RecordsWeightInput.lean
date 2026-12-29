module

public import Cerny.PhaseDiffuseInput
public import Cerny.PulseGate
public import Cerny.RecordsStopReadout

/-! # G. Weighted code and short-mask interfaces. -/

@[expose] public section
noncomputable section

namespace Cerny.Weight

open Stat Diffuse Rowan

universe u

variable {n k T H B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z : Finset (Fin n)} {G F : Draw ι} {ρ c M E : ℝ}
    {a w : List ι} {p : Fin n → ℝ}

/-- Terminal labels of the correct restricted size, tested against one floor row.
The route law, chosen before the terminal, is also the law in all tests. -/
structure Calibration (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (G : Draw ι)
    (X Z : Finset (Fin n)) (u : List ι) (p : Fin n → ℝ)
    (k : ℕ) (c : ℝ) (T : ℕ) (M E : ℝ) : Prop where
  input : Diffuse.Input A Y u Z k M
  inside : X ⊆ Y
  omit_bound : ((Y \ X).card : ℝ) ≤ M
  positive : 0 < c
  low : c ≤ 1
  floor : ∀ x ∈ X, c ≤ p x
  zero : ∀ x ∉ X, p x = 0
  test : ∀ v : List ι, v.length ≤ T →
    G.law.mean (fun i => ((Z.filter fun y =>
      c / 8 ≤ |A.pushRow (v ++ G.word i ++ u) p y - 1|).card : ℝ)) ≤ E

end Cerny.Weight

namespace Cerny.Pulse

open Filter

universe u

/-- Uniform control of small pattern cells for all masks in a short list,
on one power-dense support fixed before the list is chosen. -/
def Base {S : Sequence.{u}} (P : CaseASequence S) (β z t : ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ i in atTop,
    ∃ X ⊆ (S.A i).fullImage (P.q i).B,
      (((S.A i).fullImage (P.q i).B \ X).card : ℝ) ≤ (S.n i : ℝ)^(1-σ) ∧
      ∀ L : Finset (List (S.Letter i)), L.card ≤ powerBudget (S.n i) z →
        (∀ v ∈ L, IsReturn (P.q i).B v ∧ v.length ≤ powerBudget (S.n i) t) →
        ((sites (S.A i) (P.q i).B X L (powerBudget (S.n i) β)).card : ℝ)
          ≤ (S.n i : ℝ)^(1-σ)

end Cerny.Pulse

