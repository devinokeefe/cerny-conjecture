module

public import Cerny.ThreePulsePlace
public import Cerny.ThreePulseCuts

/-! # First tree. Every well placed disturbance removes one old singleton -/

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

theorem gain (f : Fin n → κ)
    (hi : A.act Y v ⊆ Y) (ht : A.act Y w ⊆ Y)
    (h : ∀ x ∈ Y, x ∉ I →
      UniqueOrigin Y (fun z => A.evalFrom z w) x ∧
      A.evalFrom x w ∉ bad Y f (singles A Y w) (2*d))
    (hl : d ≤ (Y \ singles A Y v).card)
    (hu : (Y \ singles A Y v).card ≤ 3*d)
    (hc : 100*((Y \ singles A Y v) ∩ I).card ≤ 33*d) :
    4*cuts Y f (singles A Y w) + d ≤ 4*cuts Y f (singles A Y (v++w)) ∧
      (Y \ singles A Y (v++w)).card ≤ (Y \ singles A Y w).card + 3*d := by
  let W := Y \ singles A Y v
  let S := singles A Y w
  let T := singles A Y (v++w)
  have hs : S ⊆ Y := filter_subset _ _
  have ht' : T ⊆ Y := filter_subset _ _
  have hflip : (S \ T).card + (T \ S).card ≤ W.card := by
    refine le_trans (bound_flips hs ht' ?_) (A.card_act_le W w)
    intro y _ hy
    simp only [S,T,singles,mem_filter]
    exact and_congr_right fun _ => (unchanged hi hy).symm
  have hgood : (W \ I).card ≤ ((S \ T) \ bad Y f S (2*d)).card := by
    let V := W \ I
    have hv : V ⊆ Y := sdiff_subset.trans sdiff_subset
    have hg (x) (hx : x ∈ V) := h x (hv hx) (mem_sdiff.mp hx).2
    have hinj : Set.InjOn (fun x => A.evalFrom x w) ↑V :=
      fun _ hx y hy he => (hg y hy).1 _ (hv hx) he
    rw [← (A.card_act_eq_iff V w).mpr hinj]
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := A.mem_act.mp hy
    obtain ⟨h₁,h₂⟩ := hg x hx
    have h₃ : A.evalFrom x w ∈ S := mem_filter.mpr
      ⟨ht (A.mem_act.mpr ⟨x,hv hx,rfl⟩),singleton (hv hx) h₁⟩
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h₃,?_⟩,h₂⟩
    intro hnew
    exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2
      (mem_filter.mpr ⟨hv hx,(one_shift hi h₁).mp (mem_filter.mp hnew).2⟩)
  change 4*cuts Y f S+d ≤ 4*cuts Y f T ∧ (Y \ T).card ≤ (Y \ S).card+3*d
  change d ≤ W.card at hl
  change W.card ≤ 3*d at hu
  change 100*(W ∩ I).card ≤ 33*d at hc
  have he := cuts_update (d:=d) f hs ht' (by omega)
  have hh := card_sdiff_add_card_inter W I
  have ha := card_sdiff_add_card_inter S T
  have hb : (S ∩ T).card ≤ T.card := card_le_card inter_subset_right
  rw [card_sdiff_of_subset ht',card_sdiff_of_subset hs]
  omega

end Cerny.Triple
