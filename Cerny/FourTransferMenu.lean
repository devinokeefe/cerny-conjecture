module

public import Cerny.FourTransferInput
public import Cerny.FourNatarajan

/-! # Coupling (68). From too many ordered arrays to prescribed binary choices -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan
open scoped Classical

universe u

variable {n B d t h T C k L r : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {a b v w : List ι} {α ρ D E F : ℝ} {G : Draw ι}
    {Y U X Z : Finset (Fin n)}

open Real

structure Menu (A : DFA ι (Fin n)) (a : List ι) (t : ℕ)
    (X : Finset (Fin n)) (x y : Fin n → Fin n) : Prop where
  sub : X ⊆ A.fullImage a
  diff : ∀ i ∈ X, x i ≠ y i
  left : ∃ f : List ι, f.length ≤ t ∧ ∀ i ∈ X, A.evalFrom i (f++a) = x i
  right : ∃ f : List ι, f.length ≤ t ∧ ∀ i ∈ X, A.evalFrom i (f++a) = y i
  choices : ∀ Z : Finset (Fin n), ∃ f : List ι, f.length ≤ t ∧
    ∀ i ∈ X, A.evalFrom i (f++a) = if i ∈ Z then x i else y i

theorem returns_nonempty (A : DFA ι (Fin n)) (a : List ι) (t : ℕ) :
    (A.orderedReturns a t).Nonempty :=
  ⟨_,A.mem_orderedReturns a |>.mpr ⟨[],Nat.zero_le _,rfl⟩⟩

theorem menu
    (hh : r*log (1+(n:ℝ)^3) < log ((A.orderedReturns a t).card:ℝ)) :
    ∃ (X : Finset (Fin n)) (x y : Fin n → Fin n), r ≤ X.card ∧ Menu A a t X x y := by
  have hm : (1 + Fintype.card ↥(A.fullImage a) * Fintype.card (Fin n)^2)^r <
      (A.orderedReturns a t).card := by
    rw [Fintype.card_coe,Fintype.card_fin]
    have hc : (A.fullImage a).card ≤ n :=
      (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hm : (1 + (A.fullImage a).card * n^2)^r ≤ (1+n^3)^r := by
      rw [show n^3 = n*n^2 by ring]
      exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _) _
    refine hm.trans_lt (lt_of_not_ge ?_)
    intro h
    have hpos := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr (returns_nonempty A a t))
    have hb := log_le_log hpos (Nat.cast_le.mpr h)
    push_cast at hb
    rw [Real.log_pow] at hb
    exact (not_lt_of_ge hb) hh
  obtain ⟨S,x,y,hs,hx,hy,hd,hc⟩ := Prescribed.choices _ r hm
  obtain ⟨p,hp,rfl⟩ := (A.mem_orderedReturns a).mp hx
  obtain ⟨q,hq,rfl⟩ := (A.mem_orderedReturns a).mp hy
  refine ⟨S.image Subtype.val,(fun i => A.evalFrom i (p++a)),
    (fun i => A.evalFrom i (q++a)),?_,?_,?_,⟨p,hp,fun _ _ => rfl⟩,
    ⟨q,hq,fun _ _ => rfl⟩,?_⟩
  · rw [card_image_of_injective _ Subtype.val_injective]
    exact hs
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact x.property
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact hd x hx
  · intro Z
    obtain ⟨f,hf,he⟩ := hc (fun i => decide (i.val ∈ Z))
    obtain ⟨w,hw,rfl⟩ := (A.mem_orderedReturns a).mp hf
    refine ⟨w,hw,?_⟩
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    simpa only [decide_eq_true_eq] using he x hx

end Cerny.Four
