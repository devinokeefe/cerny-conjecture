module

public import Cerny.ChartEntropy
public import Cerny.PhaseDraw
public import Cerny.CorrectionRows

/-!
# Rowan (1)–(7). Inputs for the stopped reverse product

The initial row has mass |Y|, every positive coordinate is bounded
away from zero, and applying one fresh draw to a state gives a law
near the normalized initial row. The excess estimate is kept separate
to allow the cap and the error to come from a later price.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Stat

variable {ι : Type*} {n : ℕ}

/-- A small positive coordinate separated from the nonnegative integers
by a fixed proportion of its size. -/
def Mark (B v : ℝ) (P : Fin n → ℝ) (x : Fin n) : Prop :=
  0 < P x ∧ P x ≤ B ∧ ∀ l : ℕ, v * P x ≤ |P x - l|

/-- The independent mixer and its initial counting row. -/
structure Floor (A : DFA ι (Fin n)) (Y U : Finset (Fin n)) (G : Draw ι)
    (p : Fin n → ℝ) (C : ℕ) (c D ρ : ℝ) : Prop where
  nonempty : Y.Nonempty
  subset : U ⊆ Y
  positive : 0 < c
  floor : ∀ x ∈ U, c ≤ p x
  outside : ∀ x ∉ U, p x = 0
  mass : ∑ x, p x = Y.card
  close : (∑ x, |p x - flag (x ∈ U)|) ≤ D
  room : ∀ i, (G.word i).length ≤ C
  maps : ∀ i, A.act Y (G.word i) ⊆ U
  reference : ∀ x, (Y.card : ℝ) *
    (A.wordLaw G.law G.word (FiniteLaw.uniformOn Y nonempty)).wt x = p x
  mix : ∀ x, (G.law.transport (fun i => A.evalFrom x (G.word i))).lone
    (A.wordLaw G.law G.word (FiniteLaw.uniformOn Y nonempty)) ≤ ρ

/-- Rowan (1). Excess above a physical count threshold after every suffix. -/
def Excess (A : DFA ι (Fin n)) (p : Fin n → ℝ) (C : ℕ) (b price ρ : ℝ) : Prop :=
  ∀ v : List ι, ∑ x, max (A.pushRow v p x - b) 0 ≤ price * (v.length + (C : ℝ)) + ρ

/-- A bounded per-coordinate estimate decoded from a finite record
outside one fixed exceptional set. -/
def Recorded {Ω : Type*} [Fintype Ω] (d : FiniteLaw Ω) (P : Ω → Fin n → ℝ)
    (Y H : Finset (Fin n)) (B u L : ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (A : Ω → T) (f : T → Fin n → ℝ),
    (d.transport A).entropy ≤ L ∧ (∀ t x, 0 ≤ f t x ∧ f t x ≤ B) ∧
    ∀ i x, x ∈ Y → x ∉ H → |f (A i) x - min (P i x) B| ≤ B * u

end Cerny.Rowan
