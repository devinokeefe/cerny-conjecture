module

public import Cerny.RecordsStopSparse
public import Cerny.PhaseFastPair

/-!
# G. Interfaces for the averaged adjacency relation

The route mixer is fixed before the terminal partition. A second
finite law then supplies independent prefixes. The output classes are
fixed before any later mask is tested.
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Stat

universe u

variable {n : ℕ} {ι : Type u}

/-- A fibre restricted to the first chart Y. -/
def cell (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (w : List ι) (z : Fin n) :=
  Y.filter fun x => A.evalFrom x w = z

/-- Eligibility of terminal labels is determined before any prefix. -/
structure Input (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (u : List ι) (Z : Finset (Fin n))
    (k : ℕ) (S : ℝ) : Prop where
  size : ∀ z ∈ Z, (cell A Y u z).card = k
  miss : (↑(Y.card - k * Z.card) : ℝ) ≤ S

def adjacent (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (w : List ι) (C : Finset (Fin n))
    (x y : Fin n) : Prop :=
  x ∈ Y ∧ y ∈ Y ∧ x ≠ y ∧ A.evalFrom x w = A.evalFrom y w ∧ A.evalFrom x w ∈ C

def word (F G : Draw ι) (u : List ι) (i : F.Ω × G.Ω) : List ι :=
  F.word i.1 ++ G.word i.2 ++ u

def matrix (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (u : List ι)
    (F G : Draw ι) (C : F.Ω × G.Ω → Finset (Fin n)) (x y : Fin n) : ℝ :=
  (F.law.prod G.law).prob fun i => adjacent A Y (word F G u i) (C i) x y

def rowDist (M : Fin n → Fin n → ℝ) (x y : Fin n) : ℝ := ∑ z, |M x z - M y z|

/-- The first draw F is independent of G. Each retained output of a
realization uses its entire restricted fibre under the actual word. -/
structure Output (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (u : List ι)
    (Z : Finset (Fin n)) (k : ℕ) (S : ℝ) (F G : Draw ι)
    (C : F.Ω × G.Ω → Finset (Fin n)) (X : Finset (Fin n)) (cl : Fin n → Fin n)
    (β δ b : ℝ) : Prop where
  length : ∀ i, (F.word i).length ≤ powerBudget n b
  sub : ∀ i, C i ⊆ Z
  size : ∀ i, ∀ z ∈ C i, (cell A Y (word F G u i) z).card = k
  miss : (F.law.prod G.law).mean (fun i => (↑(Y.card - k * (C i).card) : ℝ)) ≤
    S + (n : ℝ)^(1-δ)
  inside : X ⊆ Y
  omit_bound : ((Y \ X).card : ℝ) ≤ (n : ℝ)^(1-δ)
  large : ∀ x ∈ X, (n : ℝ)^β ≤ ((X.filter fun y => cl y = cl x).card : ℝ)
  diameter : ∀ x ∈ X, ∀ y ∈ X, cl x = cl y →
    rowDist (matrix A Y u F G C) x y ≤ (n : ℝ)^(-δ)

/-- The same mixer works for every terminal word and eligibility set. -/
structure Law (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (G : Draw ι) (k : ℕ)
    (β δ b : ℝ) : Prop extends
    Rowan.Route A Y G (powerBudget n b) (powerBudget n (1-δ)) ((n:ℝ)^(-12:ℝ)) where
  rows : ∀ (u : List ι) (Z : Finset (Fin n)) (S : ℝ), Input A Y u Z k S →
    ∃ F : Draw ι, ∃ C : F.Ω × G.Ω → Finset (Fin n), ∃ X : Finset (Fin n),
      ∃ cl : Fin n → Fin n, Output A Y u Z k S F G C X cl β δ b

end Cerny.Diffuse
