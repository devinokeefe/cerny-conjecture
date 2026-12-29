module

public import Cerny.ThreeMarkerCode
public import Cerny.CaseASequence
public import Cerny.PulseList

/-! # First tree. The marker estimate required for amplification -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Finset Filter Pulse Stat
open scoped Classical

universe u

variable {S : Sequence.{u}} {n H d k : ℕ} {ι : Type u}
    {A : DFA ι (Fin n)} {m : Code ι} {X Y Z I : Finset (Fin n)}
    {b v w u q : List ι} {x y : Fin n} {L : Finset (List ι)}

def Code.large (m : Code ι) (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (L : Finset (List ι)) (K : ℕ) :=
  Y.filter fun x => K < (Y.filter fun y => ∀ v ∈ L, m.mark A Y v x ↔ m.mark A Y v y).card

def MarkerBase (P : CaseASequence S) : Prop :=
  ∃ a β c : ℝ, ∃ K : ℕ, 2 < a ∧ a < P.D.p ∧ 0 < β ∧ 0 < c ∧
    ∀ z t : ℝ, 0 < z → P.D.p < t → t + z < 3 →
      ∀ᶠ i in atTop,
        let A := S.A i
        let b := (P.q i).B
        let Y := A.fullImage b
        let n := S.n i
        ∃ m : Code (S.Letter i), m.words.card ≤ K ∧
          (∀ w ∈ m.words, A.act Y w ⊆ Y ∧ w.length ≤ powerBudget n a) ∧
          ∀ L : Finset (List (S.Letter i)), L.card ≤ powerBudget n z →
            (∀ v ∈ L, IsReturn b v ∧ v.length ≤ powerBudget n t) →
            c*n ≤ (m.large A Y L (powerBudget n β)).card

end Cerny.Triple
