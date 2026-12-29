module

public import Cerny.CaseAOrdered
public import Cerny.RecordsStopRoute
public import Cerny.RecordsStopProduct

/-! # Coupling (68)–(71). Ordered count on the cheap chart -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan
open scoped Classical

universe u

variable {n B d t h T C k L r : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {a b v w : List ι} {α ρ D E F : ℝ} {G : Draw ι}
    {Y U X Z : Finset (Fin n)}

def transferFee (n d : ℕ) (ρ D : ℝ) : ℝ := D+n*ρ+2*d

def Transfer : Prop :=
  ∀ {n B d t h T C k L r : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {a b : List ι} {α ρ D E F : ℝ} {G : Draw ι},
    Route A (A.fullImage a) G B d ρ → 0 < α → α*n ≤ A.rank b →
    0 < C → k ≤ n*C → Short.PairChoice A b (n^2) L →
    k*L ≤ n^2 → k*L ≤ T → B+t+a.length+T ≤ h →
    Real.log ((A.orderedReturns b h).card:ℝ) ≤ E →
    (∀ v : List ι, v.length ≤ h →
      (↑(A.rank b - (A.act (A.fullImage b) (v++b)).card):ℝ) ≤ D) →
    (∀ v : List ι, v.length ≤ T →
      (↑(A.rank a - (A.act (A.fullImage a) v).card):ℝ) ≤ F) →
    (let Q := transferFee n d ρ D
     8*(n:ℝ)*C*(Q+2*E)+k*(2*Q+2*E+n/(C:ℝ)) < k*(α*r-Q-2*F)) →
    Real.log ((A.orderedReturns a t).card:ℝ) ≤ r*Real.log (1+(n:ℝ)^3)

end Cerny.Four
