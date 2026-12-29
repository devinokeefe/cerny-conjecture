module

public import Cerny.PhaseDiffuseInput
public import Mathlib.Logic.Equiv.Fintype

/-!
# G1. Permutation completion of a return
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset

variable {n D : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}

structure Completion (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (v : List ι)
    (π : Equiv.Perm (Fin n)) (D : ℕ) : Prop where
  keeps : ∀ x, π x ∈ Y ↔ x ∈ Y
  error : (Y.filter fun x => A.evalFrom x v ≠ π x).card ≤ D

/-- G1.1. Complete a section of the return to a permutation preserving Y. -/
theorem complete {v : List ι} (hy : A.act Y v ⊆ Y)
    (hd : Y.card - (A.act Y v).card ≤ D) :
    ∃ π : Equiv.Perm (Fin n), Completion A Y v π D := by
  let g := fun x => A.evalFrom x v
  have hs : Set.SurjOn g (Y : Set (Fin n)) (Y.image g) :=
    fun _ hy => mem_image.mp hy
  obtain ⟨R, hR, hinj, himage⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (Y : Set (Fin n)) (Y.image g) hs
  let f : ↥R → ↥Y := fun x => ⟨x.val, hR x.property⟩
  let b : ↥R → ↥Y := fun x => ⟨g x.val, hy (mem_image.mpr ⟨_, hR x.property, rfl⟩)⟩
  have hf : Function.Injective f := by
    intro x y he
    have hv := congrArg Subtype.val he
    exact Subtype.ext hv
  have hb : Function.Injective b := by
    intro x y he
    exact Subtype.ext (hinj x.property y.property (congrArg Subtype.val he))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f b hf hb
  let π := σ.subtypeCongr (Equiv.refl {x : Fin n // x ∉ Y})
  have hp (x : Fin n) (hx : x ∈ Y) : π x = (σ ⟨x, hx⟩).val :=
    Equiv.Perm.subtypeCongr.left_apply _ _ hx
  refine ⟨π, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Y
    · rw [hp x hx]
      exact iff_of_true (σ _).property hx
    have he : π x = x := Equiv.Perm.subtypeCongr.right_apply _ _ hx
    rw [he]
  have hm : (Y.filter fun x => A.evalFrom x v ≠ π x) ⊆ Y \ R := by
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨hx, fun h => he ?_⟩
    rw [hp x hx]
    exact (congrArg Subtype.val (hσ ⟨x, h⟩)).symm
  apply (card_le_card hm).trans
  rw [card_sdiff_of_subset (show R ⊆ Y from hR), ← card_image_iff.mpr hinj, himage]
  exact hd

end Cerny.Diffuse
