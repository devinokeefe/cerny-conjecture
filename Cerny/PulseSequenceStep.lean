module

public import Cerny.PulseSequenceTransport

/-!
# Marker amplification (8). One deterministic update of surviving labels

A mask is transported by the chosen suffix. It is read only at sites
with unique preimage on Y, even when the input potential uses Z ⊆ Y.
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse.Sequential

open Finset Real
open scoped Classical

variable {ι : Type*} {n D : ℕ} {A : DFA ι (Fin n)}
    {X Z : Finset (Fin n)} {L M : Finset (List ι)}
    {b w : List ι}

theorem read_inside (hx : X ⊆ A.fullImage b)
    (hM : ∀ v ∈ M, IsReturn b v) (v : List ι) (hv : v ∈ M) :
    A.act X v ⊆ A.fullImage b := by
  rcases hM v hv with rfl | ⟨u,rfl⟩
  · rwa [A.act_nil]
  exact returns A b u _

theorem keep (L : Finset (List ι)) (hx : X ⊆ A.fullImage b)
    (hM : ∀ v ∈ M, IsReturn b v)
    (hz : Z ⊆ A.fullImage b)
    (hw : A.act (A.fullImage b) w ⊆ A.fullImage b)
    (hd : A.rank b - (A.act (A.fullImage b) w).card ≤ D) :
    ∃ Z' ⊆ A.fullImage b, (A.fullImage b \ Z').card ≤ (A.fullImage b \ Z).card + 2*D ∧
      volume Z' (pattern A X (shift L M w)) ≤
        volume Z (refineColor (pattern A X M) (fun x => pattern A X L (A.evalFrom x w))) := by
  let Y := A.fullImage b
  let g := fun x => A.evalFrom x w
  obtain ⟨I,hI,hg⟩ := remove_bad_origins Y ∅ g
  have hu (x) (hx : x ∈ Z \ I) : UniqueOrigin Y g x :=
    (hg x (hz (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2).1
  have hi : Set.InjOn g ↑(Z \ I) := by
    intro x hx y hy he
    exact hu y hy x (hz (mem_sdiff.mp hx).1) he
  have he : (Z \ I).image g ⊆ Y := (image_subset_image
    (show Z \ I ⊆ Y from sdiff_subset.trans hz)).trans hw
  refine ⟨_,he,?_,volume_image sdiff_subset hi
    (suffix_refines (read_inside hx hM) hu)⟩
  rw [card_sdiff_of_subset he, card_sdiff_of_subset hz, card_image_iff.mpr hi]
  have hk : (Z ∩ I).card ≤ I.card := card_le_card inter_subset_right
  have hl := card_sdiff_add_card_inter Z I
  rw [card_empty, add_zero] at hI
  change Y.card - (Y.image g).card ≤ D at hd
  have hs : Z.card ≤ Y.card := card_le_card hz
  change Y.card - (Z \ I).card ≤ Y.card - Z.card + 2*D
  omega

end Cerny.Pulse.Sequential
