module

public import Cerny.RecordsModelInput

/-! # Finite input and the good physical tuple in (54) and (55) -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module

universe u

variable {n d B H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y X Z T : Finset (Fin n)}
    {a v w h D : List ι} {L R : Draw ι} {ε δ E c π : ℝ}
    {W U : Submodule ℚ (Fin n → ℚ)}

structure Frame (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι)
    (W : Submodule ℚ (Fin n → ℚ)) (L R : Draw ι) (H d : ℕ) (C α ε : ℝ) : Prop where
  connected : A.StronglyConnected
  sync : A.Synchronizing
  positive : 0 < α
  one : 1 ≤ C
  nonneg : 0 ≤ ε
  dense : α*n ≤ Y.card
  image : A.fullImage a ⊆ Y
  room : ∀ i j, (L.word i).length + 2*n + (R.word j).length + a.length ≤ H
  loss : ∀ v : List ι, v.length ≤ H → Y.card - (A.act Y v).card ≤ d
  active : 0 < finrank ℚ W
  base : carrier W ⊆ Y
  stable : Stable A a W
  disperse : ∀ S : Finset (Fin n),
    n * (finrank ℚ (spaceOn W S):ℝ) ≤ C * finrank ℚ W * (S.card + (d:ℝ))
  insert : Insertion A Y a L R ε

def Good (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (W : Submodule ℚ (Fin n → ℚ)) (v : List ι) (Z : Finset (Fin n)) : Prop :=
  Z ⊆ A.act Y v ∧ ∀ b ∈ W, ∑ z ∈ Z, push ℚ A v b z = 0

structure Lift (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (W : Submodule ℚ (Fin n → ℚ)) (L : Draw ι)
    (Z : Finset (Fin n)) (K : ℕ) (π : ℝ) : Prop where
  positive : 0 < Z.card
  bounded : Z.card ≤ K
  probability : π ≤ L.law.prob (fun i => Good A Y W (L.word i) Z)

end Cerny.Model

