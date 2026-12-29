module

public import Cerny.MarkerMetric

/-! # G. One origin for each reached member of a small cell -/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Stat Finset Filter

universe u v

variable {n : ℕ} {ι : Type u} {σ : Type v} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {P : Fin n → σ} {M : ℕ}

open scoped Classical

theorem witnesses (P : Fin n → σ) (M : ℕ) {w : List ι} (h : A.act Y w ⊆ Y) :
    ∃ T : Finset (Fin n), (small Y P M).card ≤ T.card + (Y.card - (A.act Y w).card) ∧
      ∀ z, (T.filter (fun x => P (A.evalFrom x w) = P (A.evalFrom z w))).card ≤ M := by
  let _ : Nonempty (Fin n) := ⟨A.start⟩
  let f := fun x => A.evalFrom x w
  let g := Function.invFun f
  let D := small Y P M ∩ A.act Y w
  have hg {i : Fin n} (hi : i ∈ D) : f (g i) = i := by
    obtain ⟨x, _, hx⟩ := A.mem_act.mp (mem_inter.mp hi).2
    exact Function.invFun_eq ⟨x, hx⟩
  have hD : (small Y P M).card ≤ D.card + (Y.card - (A.act Y w).card) := by
    have hs : small Y P M ⊆ Y := filter_subset _ _
    have hh := card_le_card (union_subset hs h)
    have ht := card_union_add_card_inter (small Y P M) (A.act Y w)
    unfold D
    omega
  let T := D.image g
  have hi : Set.InjOn g ↑D := by
    intro x hx y hy he
    exact (hg hx).symm.trans ((congrArg f he).trans (hg hy))
  refine ⟨T, by unfold T; rwa [card_image_of_injOn hi], ?_⟩
  intro z
  let Z := D.filter (fun i => P i = P (f z))
  have hsub : T.filter (fun x => P (A.evalFrom x w) = P (A.evalFrom z w)) ⊆ Z.image g := by
    intro y hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi', (congrArg P (hg hi')).symm.trans he⟩, rfl⟩
  apply (card_le_card hsub).trans
  apply card_image_le.trans
  rcases eq_empty_or_nonempty Z with hz|⟨i, hi'⟩
  · simp [hz]
  obtain ⟨hi', he⟩ := mem_filter.mp hi'
  have hm := (mem_filter.mp (mem_inter.mp hi').1).2
  refine (card_le_card ?_).trans hm
  intro j hj
  obtain ⟨hj, hje⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨h (mem_inter.mp hj).2, hje.trans he.symm⟩

end Cerny.Marker
