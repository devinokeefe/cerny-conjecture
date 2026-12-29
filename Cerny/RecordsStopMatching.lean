module

public import Cerny.RecordsStopMoments

/-!
# Common selector. Small transversals or many disjoint pairs
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

variable {n t : ℕ} {P : Finset (Fin n) → Prop}

def Matching (P : Finset (Fin n) → Prop) (H : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ H, S.card = 2 ∧ P S) ∧
    ∀ S ∈ H, ∀ T ∈ H, S ≠ T → Disjoint S T

def Wide (P : Finset (Fin n) → Prop) (t : ℕ) : Prop :=
  ∃ H, Matching P H ∧ t ≤ H.card

theorem Wide.hit {τ : ℝ} (h : Wide P t) (hτ : 0 ≤ τ) (hu : τ ≤ 1)
    (ht : 1 ≤ (t : ℝ) * τ^2) :
    (1:ℝ)/2 ≤ (Seeds.law n hτ hu).prob
      (fun f => ∃ S : Finset (Fin n), S.card = 2 ∧ P S ∧ S ⊆ Seeds.marked f) := by
  obtain ⟨H, hm, hH⟩ := h
  have ha := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hH) (sq_nonneg _))
  apply (Seeds.hit_probability hτ hu (fun _ hs => (hm.1 _ hs).1) hm.2 ha).trans
  apply FiniteLaw.prob_mono
  rintro f ⟨S, hs, hF⟩
  exact ⟨S, (hm.1 S hs).1, (hm.1 S hs).2, hF⟩

theorem transversal (h : ¬ Wide P t) :
    ∃ U : Finset (Fin n), U.card ≤ 2*t ∧
      ∀ S : Finset (Fin n), S.card = 2 → P S → ∃ x ∈ S, x ∈ U := by
  classical
  let J := Finset.univ.filter (Matching P)
  have hJ : J.Nonempty := ⟨∅, by simp [J, Matching]⟩
  obtain ⟨H,hH,hm⟩ := Finset.exists_max_image J Finset.card hJ
  have he : Matching P H := (Finset.mem_filter.mp hH).2
  have hh : H.card < t := lt_of_not_ge (fun ht => h ⟨H,he,ht⟩)
  refine ⟨H.biUnion id, ?_, ?_⟩
  · apply (Finset.card_biUnion_le_card_mul H id 2 (fun S hs => (he.1 S hs).1.le)).trans
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hh.le
  intro S hs hp
  by_contra hnone
  have hd (T) (ht : T ∈ H) : Disjoint S T := Finset.disjoint_left.mpr
    (fun x hx hx' => hnone ⟨x, hx, Finset.mem_biUnion.mpr ⟨T,ht,hx'⟩⟩)
  have hnot : S ∉ H := by
    intro hS
    have ho := disjoint_self.mp (hd S hS)
    rw [show S = ∅ from ho] at hs
    contradiction
  have hmatch : Matching P (insert S H) := by
    constructor
    · intro T ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact ⟨hs,hp⟩
      exact he.1 T ht
    intro X hx Y hy hne
    rcases Finset.mem_insert.mp hx with rfl|hx' <;>
      rcases Finset.mem_insert.mp hy with rfl|hy'
    · exact (hne rfl).elim
    · exact hd _ hy'
    · exact (hd _ hx').symm
    · exact he.2 X hx' Y hy' hne
  have hm' := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmatch⟩)
  rw [Finset.card_insert_of_notMem hnot] at hm'
  omega

end Cerny.Rowan
