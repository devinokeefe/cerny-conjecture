module

public import Cerny.ThreeMarkerResult
public import Cerny.ThreePulseInput

/-!
# Selector pulses (7)–(8). Active and agreeing incidences
-/

@[expose] public section

namespace Cerny.Triple

open Finset Stat Diffuse _root_.Cerny.Triple.Tree

variable {n : ℕ} {ι : Type*}

def Active (A : DFA ι (Fin n)) (Y B₀ : Finset (Fin n)) (ρ : Fin n → ℝ)
    (u g : List ι) (C : Finset (Finset (Fin n))) (x : Fin n) : Prop :=
  doubleAt A Y B₀ u x ∧ ∃ T ∈ C, x ∈ T ∧ fits ρ (A.hits Y u T) ∧
    fits ρ (A.hits Y (g++u) T)

def Agree (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (m : Code ι)
    (L : Finset (List ι)) (C : Finset (Finset (Fin n))) (x : Fin n) : Prop :=
  ∃ T ∈ C, x ∈ T ∧ ∀ v ∈ L, agrees T (m.mark A Y v)

end Cerny.Triple
