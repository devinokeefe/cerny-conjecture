module

public import Cerny.RecordsFourDisperse
public import Cerny.FourStable
public import Cerny.CaseAOrdered

/-!
# Common linear model. The insertion law and the successful tuple

The observable contains only outputs of labels in Y. In particular
the word in the hidden factor need not be inferred from this data.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module

universe u

variable {n d B H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y X Z T : Finset (Fin n)}
    {a v w h D : List ι} {L R : Draw ι} {ε δ E c π : ℝ}
    {W U : Submodule ℚ (Fin n → ℚ)}

def obs (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (w : List ι) : Y → Fin n :=
  fun x => A.evalFrom x.val w

def run (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι)
    (L R : Draw ι) (h : List ι) (i : L.Ω) (j : R.Ω) : Y → Fin n :=
  obs A Y (L.word i ++ (h ++ (R.word j ++ a)))

structure Insertion (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι)
    (L R : Draw ι) (ε : ℝ) : Prop where
  left : ∀ h : List ι, h.length ≤ 2*n →
    L.law.mean (fun i => (R.law.transport (run A Y a L R [] i)).lone
      (R.law.transport (run A Y a L R h i))) ≤ ε
  right : ∀ h : List ι, h.length ≤ 2*n →
    R.law.mean (fun j => (L.law.transport (fun i => run A Y a L R [] i j)).lone
      (L.law.transport (fun i => run A Y a L R h i j))) ≤ ε

structure Tuple (A : DFA ι (Fin n)) (a : List ι) (R : Draw ι)
    (W : Submodule ℚ (Fin n → ℚ)) (V : R.Ω → Submodule ℚ (Fin n → ℚ))
    (Z : Finset (Fin n)) (K : ℕ) (E ε : ℝ) : Prop where
  positive : 0 < Z.card
  bounded : Z.card ≤ K
  le : ∀ j, V j ≤ W
  codim : ∀ j, (finrank ℚ W : ℝ) ≤ finrank ℚ (V j) + E
  success : ∀ h : List ι, h.length ≤ n →
    R.law.prob (fun j => ¬∀ b ∈ V j, ∑ x ∈ Z,
      b (A.evalFrom x (h ++ (R.word j ++ a))) = 0) ≤ ε

end Cerny.Model

