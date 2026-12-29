module

public import Cerny.PhaseDraw
public import Cerny.MarkerBall
public import Cerny.RecordsProfile

/-! # G. Frequencies and disagreement of labels -/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Stat Finset

universe u v

variable {n : ℕ} {ι : Type u} {σ : Type v}

def freq (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (L : Draw ι) (x y : Fin n) : ℝ :=
  L.law.prob (fun i => x ∈ A.act Y (L.word i) ∧ y ∈ A.act Y (L.word i))

def dist (A : DFA ι (Fin n)) (P : Fin n → σ) (R : Draw ι) (b : List ι)
    (x y : Fin n) : ℝ :=
  R.law.prob (fun j => P (A.evalFrom x (R.word j ++ b)) ≠ P (A.evalFrom y (R.word j ++ b)))

open scoped Classical in
def small (Y : Finset (Fin n)) (P : Fin n → σ) (M : ℕ) : Finset (Fin n) :=
  Y.filter (fun x => (Y.filter (fun y => P y = P x)).card ≤ M)

end Cerny.Marker
