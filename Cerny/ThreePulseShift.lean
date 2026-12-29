module

public import Cerny.ThreePulseStep
public import Cerny.ThreePulseOne

/-!
# First tree. Updating one section of a marker list

This is the section update in PulseSequenceStep, with mark_shift
providing the exact old reading at every singleton.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Filter Pulse Stat Finset
open scoped Classical

universe u

variable {S : Sequence.{u}} {n H d k : ℕ} {ι : Type u}
    {A : DFA ι (Fin n)} {m : Code ι} {X Y Z I : Finset (Fin n)}
    {b v w u q : List ι} {x y : Fin n} {L : Finset (List ι)}

open Pulse.Sequential Real

variable {D T B J K : ℕ} {R Q : Draw ι} {M : Finset (List ι)} {F : Finset (Fin n)}
    {c δ r : ℝ}

theorem shift_volume (L : Finset (List ι))
    (hm : ∀ t ∈ m.words, A.act (A.fullImage b) t ⊆ A.fullImage b)
    (hM : ∀ v ∈ M, IsReturn b v) (hz : Z ⊆ A.fullImage b)
    (hw : A.act (A.fullImage b) w ⊆ A.fullImage b)
    (hd : A.rank b - (A.act (A.fullImage b) w).card ≤ D) :
    let Y := A.fullImage b
    ∃ Z' ⊆ Y, (Y \ Z').card ≤ (Y \ Z).card + 2*D ∧
      volume Z' (m.colour A Y (shift L M w)) ≤
        volume Z (refineColor (m.colour A Y M) (fun x => m.colour A Y L (A.evalFrom x w))) := by
  let Y := A.fullImage b
  let g := fun x => A.evalFrom x w
  obtain ⟨I,hI,hg⟩ := remove_bad_origins Y ∅ g
  have hu (x) (hx : x ∈ Z \ I) : UniqueOrigin Y g x :=
    (hg x (hz (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2).1
  have hi : Set.InjOn g ↑(Z \ I) := fun _ hx y hy he => hu y hy _ (hz (mem_sdiff.mp hx).1) he
  have he : (Z \ I).image g ⊆ Y := (image_mono g
    (show Z \ I ⊆ Y from sdiff_subset.trans hz)).trans hw
  refine ⟨_,he,?_,volume_image sdiff_subset hi ?_⟩
  · rw [card_sdiff_of_subset he, card_sdiff_of_subset hz, card_image_iff.mpr hi]
    rw [card_empty, add_zero] at hI
    change Y.card - (Y.image g).card ≤ D at hd
    have ht : Z.card - I.card ≤ (Z \ I).card := le_card_sdiff _ _
    change Y.card - (Z \ I).card ≤ Y.card - Z.card + 2*D
    omega
  intro x hx y hy heq
  rw [refineColor,refineColor,Prod.mk.injEq,Code.eq_colour,Code.eq_colour]
  constructor
  · intro v hv
    have hr := read_inside (A:=A) (Subset.refl (A.fullImage b)) hM v hv
    rw [← mark_shift hm hr (hu y hy), ← mark_shift hm hr (hu x hx)]
    exact Code.eq_colour.mp heq _ (mem_union_right _ (mem_image_of_mem _ hv))
  exact fun v hv => Code.eq_colour.mp heq v (mem_union_left _ hv)

end Cerny.Triple
