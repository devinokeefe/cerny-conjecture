module

public import Cerny.CorrectionMask
public import Cerny.RecordsLength

/-!
# S2. Deterministic repair of the omitted labels

A fixed word extends the retained chart to an entire physical image by
merging omitted states into the image of a single retained state. Both
probability estimates survive any further deterministic suffix.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse

open Finset

variable {σ ι Ω : Type*} [DecidableEq σ] [Fintype Ω]
    {A : DFA ι σ} {X Y : Finset σ} {d : FiniteLaw Ω} {D : Ω → Finset σ}
    {r c L : ℝ}

theorem Evidence.act (z : Evidence X d D r c L) (A : DFA ι σ) (w : List ι) :
    Evidence (A.act X w) d (fun i => A.act (D i) w) r c L := by
  constructor
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := A.mem_act.mp ha
    exact (z.single x hx).trans
      (d.prob_mono fun i hi => A.mem_act.mpr ⟨x, hi, rfl⟩)
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := A.mem_act.mp ha
    let K := graph (A.act X w) d (fun i => A.act (D i) w) c (A.evalFrom x w)
    have hsub : K ⊆ A.act (graph X d D c x) w := by
      intro b hb
      obtain ⟨hb, hne, hl⟩ := mem_graph.mp hb
      obtain ⟨y, hy, rfl⟩ := A.mem_act.mp hb
      have hxy : x ≠ y := fun he => hne (he ▸ rfl)
      have hj : joint d D x y ≤ joint d (fun i => A.act (D i) w)
          (A.evalFrom x w) (A.evalFrom y w) :=
        d.prob_mono fun i hi => ⟨A.mem_act.mpr ⟨x, hi.1, rfl⟩, A.mem_act.mpr ⟨y, hi.2, rfl⟩⟩
      exact A.mem_act.mpr ⟨y, mem_graph.mpr ⟨hy, hxy, hj.trans_lt hl⟩, rfl⟩
    exact (Nat.cast_le.mpr ((card_le_card hsub).trans (A.card_act_le _ _))).trans (z.pairs x hx)

variable [Fintype σ]

omit [DecidableEq σ] in
theorem merge_to_root (hs : A.Synchronizing) (Y : Finset σ) (x : σ) :
    ∃ t : List ι, t.length ≤ Y.card * (Fintype.card σ).choose 2 ∧
      ∀ y ∈ Y, A.evalFrom y t = A.evalFrom x t := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert y Y hy ih =>
    obtain ⟨t, ht, h⟩ := ih
    obtain ⟨v, hv, hl⟩ := hs.short_pair (A.evalFrom y t) (A.evalFrom x t)
    refine ⟨t ++ v, ?_, ?_⟩
    · rw [List.length_append, card_insert_of_notMem hy, Nat.succ_mul]
      exact Nat.add_le_add ht hl
    · intro z hz
      rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
      rcases mem_insert.mp hz with rfl | hz
      · exact hv
      · rw [h z hz]

/-- S2(9). All future chart outputs have a retained antecedent. -/
theorem repair (hs : A.Synchronizing) (h : X ⊆ Y) (hn : X.Nonempty) :
    ∃ t : List ι, t.length ≤ (Y \ X).card * (Fintype.card σ).choose 2 ∧
      A.act Y t = A.act X t := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨t, ht, hh⟩ := merge_to_root hs (Y \ X) x
  refine ⟨t, ht, Subset.antisymm ?_ (A.act_mono h t)⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := A.mem_act.mp hz
  by_cases hy' : y ∈ X
  · exact A.mem_act.mpr ⟨y, hy', rfl⟩
  · exact A.mem_act.mpr ⟨x, hx, (hh y (mem_sdiff.mpr ⟨hy, hy'⟩)).symm⟩

end Cerny.Sparse
