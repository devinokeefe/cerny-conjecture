module

public import Cerny.KernelSpace
public import Cerny.CorrectionTransport

/-! # Ratio four. Transporting distinct coordinate evaluations to a second chart -/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan
open scoped Classical

universe u

variable {S : Sequence.{u}} {n B d M : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {R : Draw ι} {ρ ε : ℝ}

theorem nonwide (hx : x ∈ Y) (hn : x ∉ wide A Y D 1)
    (hy : y ∈ Y) (he : eval A Y D x = eval A Y D y) : x = y := by
  by_contra hne
  apply hn
  refine mem_wide.mpr ⟨hx,?_⟩
  rw [class_eq]
  exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,y,mem_filter.mpr ⟨hy,he.symm⟩,hne⟩

theorem injective_core (hs : X ⊆ Y) (hi : Set.InjOn (eval A Y D) ↑X) :
    (wide A Y D 1).card ≤ 2*(Y.card-X.card) := by
  let W := wide A Y D 1
  let f := eval A Y D
  have hsub : (W ∩ X).image f ⊆ (Y \ X).image f := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hw,hx⟩ := mem_inter.mp hx
    obtain ⟨_,hw⟩ := mem_wide.mp hw
    rw [class_eq] at hw
    obtain ⟨y,hy,t,ht,hne⟩ := one_lt_card.mp hw
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨ht,hg⟩ := mem_filter.mp ht
    by_cases h : y ∈ X
    · have htx : t ∉ X := fun h' => hne (hi h h' (he.trans hg.symm))
      exact mem_image.mpr ⟨t,mem_sdiff.mpr ⟨ht,htx⟩,hg⟩
    exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,h⟩,he⟩
  have hc := (card_le_card hsub).trans card_image_le
  have hi' : Set.InjOn f ↑(W ∩ X) :=
    fun _ hx _ hy he => hi (mem_inter.mp hx).2 (mem_inter.mp hy).2 he
  rw [card_image_iff.mpr hi'] at hc
  have hl : (W \ X).card ≤ (Y \ X).card :=
    card_le_card fun _ hx => mem_sdiff.mpr
      ⟨(mem_wide.mp (mem_sdiff.mp hx).1).1,(mem_sdiff.mp hx).2⟩
  have ha := card_sdiff_add_card_inter W X
  rw [card_sdiff_of_subset hs] at hl hc
  change W.card ≤ _
  omega

theorem transfer_one (D : List ι) (hi : A.act X w ⊆ Y) :
    (wide A Y D 1).card + 4*(A.act X w).card ≤
      2*Y.card + 2*X.card + 2*(wide A X D 1).card := by
  obtain ⟨I,hI,hg⟩ := remove_bad_origins X ∅ (fun x => A.evalFrom x w)
  rw [card_empty,add_zero] at hI
  change I.card ≤ 2*(X.card-(A.act X w).card) at hI
  let V := (X \ I) \ wide A X D 1
  have hs : V ⊆ X := sdiff_subset.trans sdiff_subset
  have hh (x) (hx : x ∈ V) : UniqueOrigin X (fun x => A.evalFrom x w) x :=
    (hg x (hs hx) (mem_sdiff.mp (mem_sdiff.mp hx).1).2).1
  have hu : Set.InjOn (fun x => A.evalFrom x w) ↑V :=
    fun _ hx y hy he => hh y hy _ (hs hx) he
  have hin : Set.InjOn (eval A Y D) ↑(A.act V w) := by
    intro x hx' y hy' he
    obtain ⟨x,hx,rfl⟩ := A.mem_act.mp hx'
    obtain ⟨y,hy,rfl⟩ := A.mem_act.mp hy'
    have h := nonwide (hs hx) (mem_sdiff.mp hx).2 (hs hy)
      (previous hi (hh x hx) (hh y hy) he)
    rw [h]
  have ht := (A.act_mono hs w).trans hi
  have he := injective_core ht hin
  have hc := card_le_card ht
  rw [(A.card_act_eq_iff V w).mpr hu] at he hc
  have hv : (X \ I).card - (wide A X D 1).card ≤ V.card := le_card_sdiff _ _
  have hw : X.card-I.card ≤ (X \ I).card := le_card_sdiff _ _
  have ha := A.card_act_le X w
  omega

end Cerny.Kernel
