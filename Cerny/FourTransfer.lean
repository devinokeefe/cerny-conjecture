module

public import Cerny.FourTransferVisible
public import Cerny.FourTransferSum

/-! # Coupling (68)–(71). Ordered-count transfer with different chart sizes -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan
open scoped Classical

universe u

variable {n B d t h T C k L r : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {a b v w : List ι} {α ρ D E F : ℝ} {G : Draw ι}
    {Y U X Z : Finset (Fin n)}

theorem transfer : Transfer.{u} := by
  intro n B d t h T C k L r ι A a b α ρ D E F G g hα hu hc hk hp hL ht hl he hloss hfast hgap
  by_contra! hh
  obtain ⟨X,x,y,hr,m⟩ := menu hh
  exact transfer_contradiction X x y hr hα hk hp hL ht
    (menu_apart g hu hl hloss m hfast)
    (menu_seen g hu hl he hloss m)
    (menu_heavy g hu hl hloss m hc)
    hgap

end Cerny.Four
