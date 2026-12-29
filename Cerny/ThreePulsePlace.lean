module

public import Cerny.ThreePulseOne

/-!
# First tree. Placing all disturbed outputs

A disturbed output is one with multiplicity different from one.
The comparison word moves the whole set of such outputs away from
a fixed exceptional set. This includes new multiples and omissions.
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

theorem place_disturbed (q : Setup A b u H d)
    (hI : 15*I.card ≤ A.rank b) :
    ∃ v : List ι, v.length ≤ n^2 ∧
      let Y := A.fullImage b
      let W := Y \ singles A Y ((u++b)++(v++b))
      d ≤ W.card ∧ W.card ≤ 3*d ∧ 100*(W ∩ I).card ≤ 33*d := by
  let Y := A.fullImage b
  let S := A.act Y (u++b)
  let F := Y \ singles A Y (u++b)
  have hs : S ⊆ Y := returns A b u Y
  have hf : F.card ≤ 2*d := (single_loss hs).trans (Nat.mul_le_mul_left 2 q.loss.le)
  have hm : 0 < (Y.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (A.fullImage_nonempty _))
  have hc := q.connected.quadratic_comparison
  rw [Fintype.card_fin] at hc
  obtain ⟨v,hv,hfrac⟩ := hc.select_fraction Y F I (A.fullImage_nonempty _) b
  have h₀ : 100*(Y.card - (A.act Y (v++b)).card) ≤ d := q.early v hv
  have h₁ := A.card_hits_add_card_act_le Y I (v++b) []
  rw [List.append_nil, DFA.act_nil] at h₁
  have hY : 400*(A.hits Y (v++b) I).card ≤ 31*Y.card := by
    have hy : d ≤ Y.card := (q.loss.symm.le.trans (Nat.sub_le _ _))
    change 15*I.card ≤ Y.card at hI
    omega
  have ht : (400:ℝ)*(A.hits Y (v++b) I).card ≤ 31*Y.card := by exact_mod_cast hY
  have hf' : (F.card:ℝ) ≤ 2*d := by exact_mod_cast hf
  have hb : (100:ℝ)*(A.hits F (v++b) I).card ≤ 31*d := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hfrac,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg F.card),
      mul_le_mul_of_nonneg_right hf' (Nat.cast_nonneg Y.card)]
  have hb' : 100*(A.hits F (v++b) I).card ≤ 31*d := by exact_mod_cast hb
  let W := Y \ singles A Y ((u++b)++(v++b))
  let V := Y \ singles A Y (v++b)
  have hv' : V.card ≤ 2*(Y.card-(A.act Y (v++b)).card) := single_loss (returns A b v Y)
  have hse : Y \ A.act Y ((u++b)++(v++b)) ⊆ W := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hx,fun h => hh (present_of_one (mem_filter.mp h).2)⟩
  have hret : A.act Y ((u++b)++(v++b)) ⊆ Y := by
    rw [A.act_append]
    exact returns A b v _
  have hy := card_le_card hse
  rw [card_sdiff_of_subset hret,A.act_append] at hy
  have hu : d ≤ W.card := by
    have he := A.card_act_le S (v++b)
    change Y.card-(A.act S (v++b)).card ≤ W.card at hy
    have hl : Y.card-S.card = d := q.loss
    omega
  have cover (x) (hx : x ∈ W) (hn : x ∉ V) : x ∈ A.act F (v++b) := by
    obtain ⟨hy,hz⟩ := mem_sdiff.mp hx
    by_contra h
    have ho : x ∈ singles A Y (v++b) :=
      Classical.byContradiction fun h' => hn (mem_sdiff.mpr ⟨hy,h'⟩)
    exact hz (mem_filter.mpr ⟨hy,(unchanged hs h).mpr (mem_filter.mp ho).2⟩)
  have hW : W ⊆ V ∪ A.act F (v++b) := fun x hx =>
    mem_union.mpr (or_iff_not_imp_left.mpr (cover x hx))
  have hWI : W ∩ I ⊆ V ∪ A.act (A.hits F (v++b) I) (v++b) := by
    intro x hx
    obtain ⟨hx,hI⟩ := mem_inter.mp hx
    by_cases hh : x ∈ V
    · exact mem_union_left _ hh
    obtain ⟨y,hy,rfl⟩ := A.mem_act.mp (cover x hx hh)
    exact mem_union_right _ (A.mem_act.mpr ⟨y,A.mem_hits.mpr ⟨hy,hI⟩,rfl⟩)
  have hW' := (card_le_card hW).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (A.card_act_le _ _)))
  have hWI' := (card_le_card hWI).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (A.card_act_le _ _)))
  refine ⟨v,hv,hu,?_,?_⟩
  · change W.card ≤ 3*d
    omega
  · change 100*(W ∩ I).card ≤ 33*d
    omega

end Cerny.Triple
