module

public import Cerny.RecordsModelInput

/-! # The ordered observation budget for simultaneous conditioning -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Finset
open scoped Classical

universe u

variable {n H s : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a v w h : List ι} {L R : Draw ι} {ε δ : ℝ}

def count (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι) (H : ℕ) :=
  ((A.shortMaps H).image (fun f (x : ↥Y) => A.evalFrom (f x.val) a)).card

def HasInsertion : Prop :=
  ∀ (n : ℕ) (ι : Type u) (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (a : List ι) (s : ℕ) {ε : ℝ}, 0 < ε →
    64*Real.log (count A Y a (2*n*s)) < ε^2*s →
    ∃ L R : Draw ι, (∀ i j, (L.word i).length + 2*n + (R.word j).length ≤ 2*n*s) ∧
      Insertion A Y a L R ε

end Cerny.Model
