module

public import Cerny.FourDetect

/-!
# Selector pulses (29). Primitive rows after a change of chart

The threshold is still the one selected on X. On any subset Y, the
small support predecessors are absorbed into the maximal invariant
subspace there. A row at the threshold can survive only by retaining
all its nonzero entries.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module
open scoped Classical

variable {n B s d t : ℕ} {ι R : Type*} [Field R] {A : DFA ι (Fin n)}
    {a D J w : List ι} {X Y : Finset (Fin n)} {E : ℝ}
    {b : Fin n → R} {U W : Submodule R (Fin n → R)}

structure Primitive (W U : Submodule R (Fin n → R)) (s : ℕ) (b : Fin n → R) : Prop where
  mem : b ∈ W
  live : b ∉ U
  size : (supp b).card = s

structure Generated (W U : Submodule R (Fin n → R)) (s : ℕ) : Prop where
  sub : U ≤ W
  span : cut W s = W
  least : ∀ b ∈ W, b ∉ U → s ≤ (supp b).card

theorem threshold_generated (h : Threshold R A X D s E) (he : 2*E ≤ Y.card)
    (hy : Y ⊆ X) (hw : W ≤ null R A Y D) (hc : cut W s = W)
    (u : Detector A Y a W U J B d t) : Generated W U s := by
  let V := cut W (s-1)
  have hv : V ≤ cut (null R A X D) (s-1) := by
    apply Submodule.span_le.mpr
    rintro b ⟨hb,hs⟩
    obtain ⟨hn,hs'⟩ := mem_null.mp (hw hb)
    exact mem_cut (mem_null.mpr ⟨hn,hs'.trans hy⟩) hs
  have hlim : 2*(carrier V).card ≤ Y.card := by
    have hl : ((carrier V).card:ℝ) ≤ E :=
      (Nat.cast_le.mpr (card_le_card (carrier_mono hv))).trans h.below
    exact_mod_cast (mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 2 by norm_num)).trans he
  have hu := u.maximal.greatest V (cut_le _ _) (u.stable.cut _) hlim
  refine ⟨u.maximal.sub,hc,?_⟩
  intro b hb hne
  by_contra! hl
  exact hne (hu (mem_cut hb (by omega)))

theorem Generated.decompose (q : Generated W U s) :
    Submodule.span R {b | Primitive W U s b} ⊔ U = W := by
  apply le_antisymm (sup_le (Submodule.span_le.mpr (fun _ hb => hb.mem)) q.sub)
  apply le_trans q.span.ge
  apply Submodule.span_le.mpr
  rintro b ⟨hb,hs⟩
  by_cases h : b ∈ U
  · exact (show U ≤ Submodule.span R {c | Primitive W U s c} ⊔ U from le_sup_right) h
  exact (show Submodule.span R {c | Primitive W U s c} ≤
    Submodule.span R {c | Primitive W U s c} ⊔ U from le_sup_left)
    (Submodule.subset_span (s:={c | Primitive W U s c}) ⟨hb,h,le_antisymm hs (q.least b hb h)⟩)

theorem Generated.cover (q : Generated W U s) {x : Fin n}
    (hx : x ∈ carrier W) (hu : x ∉ carrier U) :
    ∃ b, Primitive W U s b ∧ b x ≠ 0 := by
  rw [← q.decompose,carrier_sup,mem_union,carrier_span] at hx
  exact hx.resolve_right hu

theorem Primitive.survive (hb : Primitive W U s b) (q : Generated W U s)
    (hw : push R A w b ∈ W) (hu : push R A w b ∉ U) :
    Primitive W U s (push R A w b) :=
  ⟨hw,hu,le_antisymm ((card_push A w b).trans_eq hb.size) (q.least _ hw hu)⟩

theorem Primitive.inj (hb : Primitive W U s b)
    (hw : Primitive W U s (push R A w b)) :
    Set.InjOn (fun y => A.evalFrom y w) ↑(supp b) := by
  apply (A.card_act_eq_iff _ _).mp
  apply le_antisymm (A.card_act_le _ _)
  rw [hb.size,← hw.size]
  exact card_le_card (supp_push Subset.rfl w)

theorem Primitive.at_image (hb : Primitive W U s b)
    (hw : Primitive W U s (push R A w b)) {x : Fin n} (hx : b x ≠ 0) :
    push R A w b (A.evalFrom x w) = b x :=
  push_unique Subset.rfl fun _ hy h => hb.inj hw hy (mem_supp.mpr hx) h

end Cerny.Four
