module

public import Cerny.PhaseModelInput
public import Cerny.PhaseModelPowers

/-! # Independent suffixes. The common sample interface in (56) -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Finset
open scoped Classical

universe u

variable {n H s : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a v w h : List ι} {L R : Draw ι} {ε δ : ℝ}

def CoverBound : Prop :=
  ∀ {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a : List ι} {L R : Draw ι} {ε α e : ℝ},
    Insertion A Y a L R ε → A.StronglyConnected →
    ∀ (J : ℕ) (I : (Fin J → (↥Y → Fin n)) → Finset (Fin n)),
    0 < α → α*n ≤ Y.card →
    (∀ i, α/2*n ≤ (A.act Y (L.word i)).card) →
    0 ≤ e →
    (∀ (i : L.Ω) (v : Fin J → R.Ω) (h : List ι), h.length ≤ n →
      ((Y \ I (fun j => run A Y a L R h i (v j))).card:ℝ) ≤ e*n) →
    ∀ x : Fin n, ∃ h : List ι, h.length ≤ n ∧
      (R.law.powers J).prob (fun v => ¬∃ i,
        x ∈ A.act (I (fun j => run A Y a L R h i (v j))) (L.word i ++ h)) ≤
      4/α*(4*e/α+J*ε)

end Cerny.Model
