module

public import Cerny.FourRows

/-!
# Support threshold (17). Coordinates of a subspace

The carrier of a linear span is exactly the union of its generating
supports. No choice of a common nonzero row on this union is needed.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module
open scoped Classical

variable {n : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {X Y : Finset (Fin n)} {w : List ι}
    {b : Fin n → R} {x : Fin n} {V W : Submodule R (Fin n → R)}

def carrier (W : Submodule R (Fin n → R)) : Finset (Fin n) :=
  univ.filter fun x => ∃ b ∈ W, b x ≠ 0

@[simp] theorem mem_carrier : x ∈ carrier W ↔ ∃ b ∈ W, b x ≠ 0 := by
  simp [carrier]

theorem supp_carrier (hb : b ∈ W) : supp b ⊆ carrier W :=
  fun _ hx => mem_carrier.mpr ⟨b,hb,mem_supp.mp hx⟩

theorem carrier_sub : carrier W ⊆ X ↔ ∀ b ∈ W, supp b ⊆ X := by
  constructor
  · exact fun h _ hb => (supp_carrier hb).trans h
  · intro h x hx
    obtain ⟨b,hb,hn⟩ := mem_carrier.mp hx
    exact h _ hb (mem_supp.mpr hn)

theorem carrier_mono (h : V ≤ W) : carrier V ⊆ carrier W :=
  carrier_sub.mpr fun _ hb => supp_carrier (h hb)

theorem carrier_sup (V W : Submodule R (Fin n → R)) :
    carrier (V ⊔ W) = carrier V ∪ carrier W := by
  apply Subset.antisymm _ (union_subset (carrier_mono le_sup_left) (carrier_mono le_sup_right))
  apply carrier_sub.mpr
  intro b hb
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hb
  apply supp_sub.mpr
  intro x hx
  simp only [mem_union,not_or] at hx
  rw [Pi.add_apply,supp_sub.mp (supp_carrier hv) x hx.1,
    supp_sub.mp (supp_carrier hw) x hx.2,add_zero]

theorem carrier_span {S : Set (Fin n → R)} :
    x ∈ carrier (Submodule.span R S) ↔ ∃ b ∈ S, b x ≠ 0 := by
  rw [mem_carrier]
  constructor
  · rintro ⟨b,hb,hx⟩
    by_contra hn
    apply hx
    clear hx
    induction hb using Submodule.span_induction with
    | mem b hb => exact Classical.byContradiction fun he => hn ⟨b,hb,he⟩
    | zero => rfl
    | add v w _ _ hv hw => simp [hv,hw]
    | smul a v _ hv => simp [hv]
  · rintro ⟨b,hb,hx⟩
    exact ⟨b,Submodule.subset_span hb,hx⟩

theorem carrier_map (W : Submodule R (Fin n → R)) (w : List ι) :
    carrier (W.map (push R A w)) ⊆ A.act (carrier W) w := by
  apply carrier_sub.mpr
  rintro _ ⟨b,hb,rfl⟩
  exact supp_push (supp_carrier hb) w

theorem carrier_null (R : Type*) [Field R] (A : DFA ι (Fin n))
    (X : Finset (Fin n)) (D : List ι) :
    carrier (null R A X D) ⊆ X :=
  carrier_sub.mpr fun _ hb => (mem_null.mp hb).2

theorem carrier_single (hw : carrier W ⊆ X) (hx : x ∈ carrier W)
    (hu : UniqueOrigin X (fun z => A.evalFrom z w) x) :
    A.evalFrom x w ∈ carrier (W.map (push R A w)) := by
  obtain ⟨b,hb,he⟩ := mem_carrier.mp hx
  refine mem_carrier.mpr ⟨_, ⟨b,hb,rfl⟩, ?_⟩
  rw [push_unique (carrier_sub.mp hw b hb) hu]
  exact he

theorem missing_map (hw : carrier W ⊆ X) (w : List ι) :
    X.card - (carrier (W.map (push R A w))).card ≤
      (X.card - (carrier W).card) + 2*(X.card - (A.act X w).card) := by
  obtain ⟨I,hi,hgood⟩ := remove_bad_origins X ∅ (fun z => A.evalFrom z w)
  have hi' : I.card ≤ 2*(X.card - (A.act X w).card) := by
    simpa only [DFA.act,card_empty,add_zero] using hi
  let S := carrier W \ I
  have hs (x) (hx : x ∈ S) : UniqueOrigin X (fun z => A.evalFrom z w) x :=
    (hgood x (hw (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2).1
  have ht : (A.act S w).card = S.card :=
    (A.card_act_eq_iff _ _).mpr fun x hx y hy he =>
      hs y hy x (hw (mem_sdiff.mp hx).1) he
  have hsub : A.act S w ⊆ carrier (W.map (push R A w)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := A.mem_act.mp hy
    exact carrier_single hw (mem_sdiff.mp hx).1 (hs x hx)
  have hbound := ht.symm.trans_le (card_le_card hsub)
  have hlow : (carrier W).card - I.card ≤ S.card := le_card_sdiff _ _
  have hm := card_le_card hw
  omega

end Cerny.Four
