module

public import Cerny.ThreePulseStep

/-! # First tree. Finite criterion for the deterministic singleton pulse -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Filter Pulse Stat Finset
open scoped Classical

universe u

variable {S : Sequence.{u}} {n H d k : ℕ} {ι : Type u}
    {A : DFA ι (Fin n)} {m : Code ι} {X Y Z I : Finset (Fin n)}
    {b v w u q : List ι} {x y : Fin n} {L : Finset (List ι)}

def Probe : Prop :=
  ∀ {ι : Type u} {n H d T M K D : ℕ} {A : DFA ι (Fin n)}
      {b u : List ι} {m : Code ι},
    Setup A b u H d →
    (∀ w ∈ m.words, A.act (A.fullImage b) w ⊆ A.fullImage b ∧
      A.rank b - (A.act (A.fullImage b) w).card ≤ D) →
    6400*(m.words.card*(2*D)) ≤ A.rank b →
    A.rank b * H ≤ d*T → 16*d ≤ K →
    6400 * Real.log n < M*Real.log 2 →
    (∀ L : Finset (List ι), L.card ≤ M →
      (∀ v ∈ L, IsReturn b v ∧ v.length ≤ T) →
      64*(A.fullImage b \ m.large A (A.fullImage b) L K).card ≤ A.rank b) →
    False

end Cerny.Triple
