module

public import Cerny.RowanGrid
public import Cerny.RowanWord

/-!
# Rowan (7). A conditional regular prior, with a deterministic fallback

Whenever a regular path exists, replace every capped word by one such
word. This replacement does not increase any path's cost. Apply the
regular record theorem to the resulting prior, and append the quantized
coordinates on the original cap event.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Finset Real Stat

variable {n C : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {p : Fin n → ℝ} {Y : Finset (Fin n)} {B u E L₀ L₁ : ℝ}

/-- The display theorem is needed only for priors with no marks.
The exceptional set can depend on the prior, but is common to all draws. -/
def Coding (A : DFA ι (Fin n)) (p : Fin n → ℝ) (Y : Finset (Fin n))
    (C : ℕ) (B u E L₀ L₁ : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (d : FiniteLaw Ω) (w : Ω → List ι) (l : Ω → ℕ),
    (∀ i, (w i).length ≤ C * l i) →
    (∀ i, A.act Y (w i) ⊆ Y) →
    (∀ i x, x ∈ Y → ¬ Mark B u (A.pushRow (w i) p) x) →
    ∃ H ⊆ Y, (H.card : ℝ) ≤ E ∧ Recorded d (fun i => A.pushRow (w i) p)
      Y H B u (L₀ + L₁ * d.mean (fun i => (l i : ℝ)))

end Cerny.Rowan
