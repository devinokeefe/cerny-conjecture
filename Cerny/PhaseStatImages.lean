module

public import Cerny.RecordsCounts

/-!
# S2. Two independently sampled short images

The origin and target sets can differ. Every origin in the first
set lies in Z a or in E. Every final output lies in the second set.
-/

@[expose] public section

namespace DFA

variable {ι σ : Type*} [DecidableEq σ] (A : DFA ι σ)

/-- S2.4. Count target outputs from two sources after a common suffix. -/
theorem two_images (X Y Z E D : Finset σ) (a v : List ι)
    (hX : X ⊆ A.act Z a ∪ E) (hY : A.act X v ⊆ Y) :
    (A.act X v).card ≤
    (Y \ D).card + (A.hits Z (a ++ v) D).card + (A.hits E v D).card := by
  let H := A.hits Z (a ++ v) D
  let K := A.hits E v D
  have hu : A.act X v ⊆ ((Y \ D) ∪ A.act H (a ++ v)) ∪ A.act K v := by
    intro y hy
    by_cases hd : y ∈ D
    · obtain ⟨x, hx, rfl⟩ := A.mem_act.mp hy
      rcases Finset.mem_union.mp (hX hx) with ha | he
      · obtain ⟨z, hz, rfl⟩ := A.mem_act.mp ha
        rw [← evalFrom_of_append] at hd ⊢
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (A.mem_act.mpr ⟨z, A.mem_hits.mpr ⟨hz, hd⟩, rfl⟩))
      · exact Finset.mem_union_right _ (A.mem_act.mpr ⟨x, A.mem_hits.mpr ⟨he, hd⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hY hy, hd⟩))
  apply (Finset.card_le_card hu).trans
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add le_rfl (A.card_act_le H _))) (A.card_act_le K v)

end DFA
