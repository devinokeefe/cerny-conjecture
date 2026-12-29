module

public import Cerny.RecordsModelFrame
public import Cerny.CaseALargeSupport

/-! # The fixed suffix and the dispersed chart before insertion -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module

universe u

variable {n d B H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y X Z T : Finset (Fin n)}
    {a v w h D : List ι} {L R : Draw ι} {ε δ E c π : ℝ}
    {W U : Submodule ℚ (Fin n → ℚ)}

open Chart

variable {C α : ℝ}

structure Prepared (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι)
    (W : Submodule ℚ (Fin n → ℚ)) (D : List ι) (d : ℕ) (C α ζ : ℝ) : Prop where
  length : a.length ≤ powerBudget n (2-10*ζ)
  dense : α*n ≤ Y.card
  image : A.fullImage a ⊆ Y
  active : 0 < finrank ℚ W
  base : carrier W ⊆ Y
  stable : Stable A a W
  disperse : ∀ S : Finset (Fin n),
    n * (finrank ℚ (spaceOn W S):ℝ) ≤ C * finrank ℚ W * (S.card + (d:ℝ))
  null : W ≤ Four.null ℚ A Y D
  live : α*n ≤ (A.act Y D).card

open Filter

def HasPrepared {S : Sequence.{u}} (P : CaseASequence S) (r : P.PreTwo) : Prop :=
  ∀ {ζ : ℝ}, 0 < ζ → 40*ζ ≤ r.ξ →
    ∃ C α : ℝ, 1 ≤ C ∧ 0 < α ∧ ∀ᶠ i in atTop,
      let A := S.A i
      let b := r.first.a i
      let Y := A.fullImage b
      let D := r.selector.D i
      let d := powerBudget (S.n i) (1-4*ζ)
      ∃ J W, Prepared A Y (b++J) W D d C α ζ

end Cerny.Model

