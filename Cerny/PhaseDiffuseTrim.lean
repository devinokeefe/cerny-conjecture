module

public import Cerny.PhaseDiffusePerm

/-!
# G2. Transferring terminal cells to a longer prefix

Only the terminal labels reached from a changed origin, either by
the actual map or by its completion, must be discarded.
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset

variable {n D k : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y C : Finset (Fin n)} {v w : List ι} {π : Equiv.Perm (Fin n)}

def trim (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (v : List ι)
    (π : Equiv.Perm (Fin n)) (w : List ι) (C : Finset (Fin n)) : Finset (Fin n) :=
  let E := Y.filter fun x => A.evalFrom x v ≠ π x
  C \ (E.image (fun x => A.evalFrom x (v ++ w)) ∪ E.image (fun x => A.evalFrom (π x) w))

theorem trim_subset : trim A Y v π w C ⊆ C := sdiff_subset

theorem trim_agree {x : Fin n} (hx : x ∈ Y)
    (hz : A.evalFrom x (v ++ w) ∈ trim A Y v π w C) : A.evalFrom x v = π x := by
  by_contra hn
  exact (mem_sdiff.mp hz).2 (mem_union_left _
    (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hn⟩, rfl⟩))

theorem trim_back {x : Fin n} (hx : x ∈ Y)
    (hz : A.evalFrom (π x) w ∈ trim A Y v π w C) : A.evalFrom x v = π x := by
  by_contra hn
  exact (mem_sdiff.mp hz).2 (mem_union_right _
    (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hn⟩, rfl⟩))

namespace Completion

variable (h : Completion A Y v π D)
include h

theorem trim_loss (w : List ι) (C : Finset (Fin n)) :
    C.card - (trim A Y v π w C).card ≤ 2 * D := by
  let E := Y.filter fun x => A.evalFrom x v ≠ π x
  let H := E.image (fun x => A.evalFrom x (v ++ w)) ∪ E.image (fun x => A.evalFrom (π x) w)
  have he : E.card ≤ D := h.error
  have hh : H.card ≤ 2 * D := by
    rw [two_mul]
    exact (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans he) (card_image_le.trans he))
  apply le_trans _ hh
  exact Nat.sub_le_iff_le_add.mpr ((card_le_card
    (show C ⊆ H ∪ (C \ H) from by intro x hx; simp [hx])).trans (card_union_le _ _))

theorem trim_size (hc : ∀ z ∈ C, (cell A Y w z).card = k)
    (z : Fin n) (hz : z ∈ trim A Y v π w C) :
    (cell A Y (v ++ w) z).card = k := by
  have he : (cell A Y (v ++ w) z).image π = cell A Y w z := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨hm, ha⟩ := mem_filter.mp hx
      have hπ := trim_agree hm (ha.symm ▸ hz)
      rw [DFA.evalFrom_of_append, hπ] at ha
      exact mem_filter.mpr ⟨(h.keeps _).mpr hm, ha⟩
    intro hy
    obtain ⟨hm, ha⟩ := mem_filter.mp hy
    obtain ⟨x, rfl⟩ := π.surjective y
    have hx := (h.keeps _).mp hm
    have hπ := trim_back hx (ha.symm ▸ hz)
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, by rw [DFA.evalFrom_of_append, hπ, ha]⟩, rfl⟩
  rw [← card_image_of_injective _ π.injective, he, hc z (trim_subset hz)]

theorem trim_adjacent {x y : Fin n}
    (ha : adjacent A Y (v ++ w) (trim A Y v π w C) x y) :
    adjacent A Y w C (π x) (π y) ∧ A.evalFrom x v ≠ A.evalFrom y v := by
  obtain ⟨hx, hy, hxy, he, hz⟩ := ha
  have h₁ := trim_agree hx hz
  have h₂ := trim_agree hy (show A.evalFrom y (v ++ w) ∈ trim A Y v π w C by rw [← he]; exact hz)
  have hu := trim_subset hz
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, h₁, h₂] at he
  rw [DFA.evalFrom_of_append, h₁] at hu
  have hd := π.injective.ne hxy
  refine ⟨⟨(h.keeps _).mpr hx, (h.keeps _).mpr hy, hd, he, hu⟩, ?_⟩
  rwa [h₁, h₂]

end Completion

end Cerny.Diffuse
