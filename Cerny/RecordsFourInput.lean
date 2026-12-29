module

public import Cerny.PhaseDiffuseInput
public import Cerny.RecordsStopReadout
public import Cerny.FanLimit

/-!
# Ratio four. The finite coverage and terminal tests

The second cap in Tests averages over a fresh, independent
lift. Its probability is required for each successful suffix.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Rowan Finset

universe u

variable {n d B t k : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Z V : Finset (Fin n)} {G : Draw ι} {ρ a δ : ℝ}

structure Cover (A : DFA ι (Fin n)) (X Y : Finset (Fin n))
    (U : Draw ι) (H : ℕ) (c : ℝ) : Prop where
  returns : U.Returns A X
  room : ∀ i, (U.word i).length ≤ H
  hit : ∀ y ∈ Y, 999 / 1000 ≤ U.law.prob (fun j => y ∈ A.act X (U.word j))
  atom : ∀ x y, U.law.prob (fun j => A.evalFrom x (U.word j) = y) ≤ c

def Capped (A : DFA ι (Fin n)) (X : Finset (Fin n)) (w : List ι)
    (Z : Finset (Fin n)) : Prop :=
  ∀ z ∈ Z, (Diffuse.cell A X w z).card ≤ 4

structure Tests (A : DFA ι (Fin n)) (X : Finset (Fin n)) (U V : Draw ι)
    (a D : List ι) (Z : Finset (Fin n)) (H M : ℕ) : Prop where
  room : ∀ i, (V.word i).length ≤ H
  small : ∀ z ∈ Z, (A.wordFibre (a ++ D) z).card ≤ M
  good : ∀ (t : List ι), t.length ≤ 3 * H → ∀ (y : Fin n),
    9 / 10 ≤ V.law.prob fun i =>
      A.evalFrom y (V.word i ++ (a ++ D)) ∈ Z ∧
      Capped A X (t ++ (V.word i ++ (a ++ D))) Z ∧
      9 / 10 ≤ U.law.prob fun j =>
        Capped A X (U.word j ++ (t ++ (V.word i ++ (a ++ D)))) Z

end Cerny.Four

