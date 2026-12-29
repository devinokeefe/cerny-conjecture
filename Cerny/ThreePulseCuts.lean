module

public import Cerny.ThreePulseOne

/-!
# First tree. Accounting for both directions of a singleton flip

First remove lost singletons, then allow arbitrary changes from a
nonsingleton value back to one. At most one unit is charged per flip.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Pulse Stat Finset
open scoped Classical

universe u

variable {S : Sequence.{u}} {n H d k : ℕ} {ι : Type u}
    {A : DFA ι (Fin n)} {m : Code ι} {X Y Z I : Finset (Fin n)}
    {b v w u q : List ι} {x y : Fin n} {L : Finset (List ι)}

open Diffuse _root_.Cerny.Triple.Tree

variable {κ : Type*} [DecidableEq κ] {D : ℕ}

theorem cuts_reverse (f : Fin n → κ) (hh : X ⊆ Y) (hz : Z ⊆ X) :
    cuts Y f Z ≤ cuts Y f X + (X \ Z).card := by
  unfold cuts
  rw [← part_card_sum f (show X \ Z ⊆ Y from sdiff_subset.trans hh), ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h₁ := cut_diff (part Y f i) hz
  have h₂ := card_sdiff_add_card_inter (part Y f i) X
  have h₃ := card_sdiff_add_card_inter (part Y f i) Z
  unfold minor
  omega

theorem changed (f : Fin n → κ) (hx : X ⊆ Y) (hz : Z ⊆ Y) :
    cuts Y f X ≤ cuts Y f Z + ((X \ Z).card + (Z \ X).card) := by
  have h₁ := cuts_loss f hx (show X ∩ Z ⊆ X from inter_subset_left)
  have h₂ := cuts_reverse f hz (show X ∩ Z ⊆ Z from inter_subset_right)
  rw [show X \ (X ∩ Z) = X \ Z by ext x; simp only [mem_sdiff,mem_inter]; tauto] at h₁
  rw [show Z \ (X ∩ Z) = Z \ X by ext x; simp only [mem_sdiff,mem_inter]; tauto] at h₂
  omega

theorem cuts_update (f : Fin n → κ) (hx : X ⊆ Y) (hz : Z ⊆ Y)
    (hs : (X \ Z).card ≤ 4*d) :
    cuts Y f X + 2 * ((X \ Z) \ bad Y f X (2*d)).card ≤
      cuts Y f Z + ((X \ Z).card + (Z \ X).card) := by
  have hX : X \ (X ∩ Z) = X \ Z := by ext x; simp only [mem_sdiff,mem_inter]; tauto
  have hZ : Z \ (X ∩ Z) = Z \ X := by ext x; simp only [mem_sdiff,mem_inter]; tauto
  have hs' : (X \ (X ∩ Z)).card ≤ 2*(2*d) := by rw [hX]; omega
  have h₁ := cuts_step f hx (show X ∩ Z ⊆ X from inter_subset_left) hs'
  have h₂ := cuts_reverse f hz (show X ∩ Z ⊆ Z from inter_subset_right)
  rw [hX] at h₁
  rw [hZ] at h₂
  omega

theorem bound_flips (hx : X ⊆ Y) (hz : Z ⊆ Y)
    (he : ∀ y ∈ Y, y ∉ I → (y ∈ X ↔ y ∈ Z)) :
    (X \ Z).card + (Z \ X).card ≤ I.card := by
  have h : (X \ Z) ∪ (Z \ X) ⊆ I := by
    intro y hy
    by_contra hn
    rcases mem_union.mp hy with h | h
    · exact (mem_sdiff.mp h).2 ((he y (hx (mem_sdiff.mp h).1) hn).mp (mem_sdiff.mp h).1)
    · exact (mem_sdiff.mp h).2 ((he y (hz (mem_sdiff.mp h).1) hn).mpr (mem_sdiff.mp h).1)
  have hdis : Disjoint (X \ Z) (Z \ X) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  rw [← card_union_of_disjoint hdis]
  exact card_le_card h

end Cerny.Triple
