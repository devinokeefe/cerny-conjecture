module

public import Cerny.ThreePulseSweep
public import Cerny.PulseFinite

/-! # First tree. Short code prefixes change few bits of the singleton pulse -/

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


def Code.marked (m : Code ι) (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (v : List ι) :=
  univ.filter (m.mark A Y v)

theorem Code.marked_subset (hm : ∀ w ∈ m.words, A.act Y w ⊆ Y)
    (hv : A.act Y v ⊆ Y) : m.marked A Y v ⊆ Y := by
  intro x hx
  by_contra he
  apply (m.stable (p:=fun w => oneAt A Y (w++v) x) (b:=False) ?_).mp
      (mem_filter.mp hx).2
  intro w hw
  refine iff_false_intro fun h => he ?_
  have hs := present_of_one h
  rw [DFA.act_append] at hs
  exact hv (A.act_mono (hm w hw) _ hs)

theorem Code.marked_cuts (f : Fin n → κ)
    (hm : ∀ w ∈ m.words, A.act Y w ⊆ Y ∧ Y.card - (A.act Y w).card ≤ D)
    (hv : A.act Y v ⊆ Y) :
    cuts Y f (singles A Y v) ≤ cuts Y f (m.marked A Y v) + m.words.card*(2*D) := by
  have hs : singles A Y v ⊆ Y := filter_subset _ _
  have ht := marked_subset (m:=m) (fun w hw => (hm w hw).1) hv
  refine le_trans (changed f hs ht) (Nat.add_le_add_left ?_ _)
  let H := fun w => A.act (Y \ singles A Y w) v
  have he : ∀ w ∈ m.words, (H w).card ≤ 2*D := by
    intro w hw
    exact (A.card_act_le _ _).trans
      ((single_loss (hm w hw).1).trans (Nat.mul_le_mul_left _ (hm w hw).2))
  refine le_trans (bound_flips hs ht ?_) (card_biUnion_le_card_mul m.words H _ he)
  intro x hx hh
  simp only [singles, marked, mem_filter, hx, true_and, mem_univ]
  apply Iff.symm
  apply m.stable
  exact fun w hw => unchanged (hm w hw).1 fun hp => hh (mem_biUnion.mpr ⟨w,hw,hp⟩)

theorem Code.marked_refines (m : Code ι) (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (L : Finset (List ι)) (v : List ι) (x y : Fin n)
    (h : m.colour A Y (insert v L) x = m.colour A Y (insert v L) y) :
    m.colour A Y L x = m.colour A Y L y ∧ (x ∈ m.marked A Y v ↔ y ∈ m.marked A Y v) := by
  have he := eq_colour.mp h
  refine ⟨eq_colour.mpr (fun w hw => he w (mem_insert_of_mem hw)),?_⟩
  simp only [marked,mem_filter,mem_univ,true_and]
  exact he _ (mem_insert_self ..)

theorem Code.small_subset (m : Code ι) (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (L : Finset (List ι)) (hk : 16*d ≤ k) :
    small Y (m.colour A Y L) (16*d) ⊆ Y \ m.large A Y L k := by
  intro x hx
  obtain ⟨hy,he⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨hy,?_⟩
  intro h
  have hsub : (Y.filter fun y => ∀ v ∈ L, m.mark A Y v x ↔ m.mark A Y v y) ⊆
      part Y (m.colour A Y L) (m.colour A Y L x) := by
    intro y hy
    obtain ⟨hy,ht⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,(eq_colour.mpr ht).symm⟩
  exact (not_lt_of_ge ((card_le_card hsub).trans (he.le.trans hk))) (mem_filter.mp h).2

end Cerny.Triple
