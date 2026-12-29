module

public import Cerny.RecordsStopSupport
public import Cerny.RecordsStopReadout

/-!
# Stopped product. Recovery outside the common selector support
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

def Null (A : DFA ι (Fin n)) (D : List ι) (r : Fin n → ℝ) : Prop :=
  ∀ v : List ι, A.pushRow (v ++ D) r = 0

def Universal (A : DFA ι (Fin n)) (D : List ι) (K : ℕ) : Prop :=
  ∀ t : List ι, ∀ y ∈ A.fullImage t, (A.wordFibre t y).card ≤ K →
    ∀ r : Fin n → ℝ, (∀ v : List ι, A.pushRow (v ++ t) r y = 0) → Null A D r

variable {D : List ι} {K : ℕ}

theorem Null.stable (A : DFA ι (Fin n)) (D : List ι)
    (r : Fin n → ℝ) (h : Null A D r) (u : List ι) : Null A D (A.pushRow u r) := by
  intro v
  rw [← DFA.pushRow_append, ← List.append_assoc]
  exact h _

theorem Universal.recovery (h : Universal A D K) (Y : Finset (Fin n)) :
    Recovery A Y (possible Y (Null A D)) K := by
  intro t y hy hk r hr u hu x hx hv
  by_contra hn
  have hs : rowSupport (A.pushRow u r) ⊆ Y :=
    (pushRow_support (A := A) u (Finset.subset_univ _)).trans hu
  exact hv (mem_possible.mpr
    ⟨hx, A.pushRow u r, Null.stable A D r (h t y hy hk r hr) u, hs, hn⟩)

theorem Route.null_alternative (g : Route A Y G B d ρ) (D : List ι) :
    let V := possible Y (Null A D)
    (V.card : ℝ) ≤ 2 * (Y.card * ρ + 4 * d) ∨
      ((Y \ V).card : ℝ) ≤ 2 * (Y.card * ρ + 4 * d) :=
  g.alternative (possible_subset Y _) (possible_survives A Y (Null.stable A D))

end Cerny.Rowan
