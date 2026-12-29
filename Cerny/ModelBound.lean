module

public import Cerny.RecordsModelFrame

/-!
# Common linear model (54)–(60). The finite comparison

The lower bound uses dispersion and random physical samples.
The upper bound uses a single assignment learned from independent observations.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Finset Module

universe u

def Bound : Prop :=
  ∀ {n H d K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y Z : Finset (Fin n)}
    {a : List ι} {L R : Draw ι} {W : Submodule ℚ (Fin n → ℚ)}
    {V : R.Ω → Submodule ℚ (Fin n → ℚ)} {C α ε E ε' : ℝ},
    Frame A Y a W L R H d C α ε → Tuple A a R W V Z K E ε' →
    ∀ (M J r : ℕ) (e δ η : ℝ),
    4 ≤ n → (d : ℝ) ≤ α/2*n → 16*C*d ≤ n →
    16*(n:ℝ)^3*(1-1/(2*C*finrank ℚ W))^M < 1 →
    0 ≤ e →
    (2*((J:ℝ)+1)+(J+2:ℝ)*(2*((J:ℝ)+1)+1))*d ≤ e*n →
    4/α*(4*e/α+((J:ℝ)+1)*ε) + 1/n ≤ δ →
    0 < η → η < 1 → (3*δ/η)^r*n < 1 →
    (finrank ℚ W:ℝ)/2 ≤ E + 2*r*M/(J+1:ℝ) + M*(ε'+K*η)

end Cerny.Model
