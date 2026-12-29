module

public import Cerny.PhaseAtoms
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# B.3.4. Simultaneous avoidance by counting

The first-coordinate target avoids C and every designated pair avoids
the relation B. This single deterministic selection suffices at every
stage of both list constructions in the private tests.
-/

@[expose] public section

namespace Cerny.Phase.Tuple

open Finset

lemma card_biUnion_mul_le {X Y : Type*} [DecidableEq X] (S : Finset Y)
    (E : Y → Finset X) {a b : ℕ} (h : ∀ y ∈ S, (E y).card * a ≤ b) :
    (S.biUnion E).card * a ≤ S.card * b := by
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  simpa using sum_le_sum h

variable {α Q I : Type*} [Fintype Q] [DecidableEq Q] {A : DFA α Q}
    {R : Finset Q} {b d : List α} {p : Q} {f J L K : ℕ}
    {q : I → Q} {P : (I → Q) → Prop}

theorem Plateau.avoid (X : Plateau A q P L J) (h : Routes A R b p d J L f)
    (i : I) (hi : Eligible A R d P i) (C : Finset Q)
    (E : Finset (I × I)) (B : Finset (Q × Q))
    (he : ∀ e ∈ E, Eligible A R d P e.1)
    (hs : ∀ e ∈ E, A.Separated (q e.1) (q e.2) (3 * J))
    (hscore : 2 * C.card * (f + 1) + 2 * E.card * B.card < R.card * (f + 1)) :
    ∃ v : List α, v.length ≤ J ∧ P (move A q v) ∧
      A.evalFrom (q i) v ∉ C ∧
      ∀ e ∈ E, (A.evalFrom (q e.1) v, A.evalFrom (q e.2) v) ∉ B := by
  classical
  let Z := C.biUnion (X.atom i)
  let Y := (E ×ˢ B).biUnion (fun z => X.joint z.1 z.2)
  have hz : Z.card * R.card ≤ C.card * (2 * X.F.card) :=
    card_biUnion_mul_le _ _ (fun a _ => X.atom_count h i hi a)
  have hy : Y.card * (R.card * (f+1)) ≤ E.card * B.card * (2 * X.F.card) := by
    rw [← card_product]
    apply card_biUnion_mul_le
    intro z hz'
    have hx := (mem_product.mp hz').1
    exact X.joint_count h z.1 (he _ hx) (hs _ hx) z.2
  have hsub : ¬ X.F ⊆ Z ∪ Y := by
    intro hh
    have h₀ : X.F.card ≤ Z.card + Y.card :=
      (card_le_card hh).trans (card_union_le _ _)
    have hup : X.F.card * (R.card * (f+1)) ≤
        X.F.card * (2 * C.card * (f+1) + 2 * E.card * B.card) := by
      apply (Nat.mul_le_mul_right _ h₀).trans
      rw [Nat.add_mul, ← Nat.mul_assoc Z.card R.card]
      apply (Nat.add_le_add (Nat.mul_le_mul_right _ hz) hy).trans
      exact le_of_eq (by ring)
    exact (Nat.mul_lt_mul_of_pos_left hscore (card_pos.mpr X.nonempty)).not_ge hup
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr hsub
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨v,hv,hv'⟩ := X.family.reaches x hx
  refine ⟨v, hv.trans (by have := X.room; omega), (by rw [hv']; exact X.family.valid _ hx), ?_, ?_⟩
  · intro hh
    apply hn
    exact mem_union_left _ (mem_biUnion.mpr ⟨_,hh,
      mem_filter.mpr ⟨hx,(congrFun hv' i).symm⟩⟩)
  · intro e he' hh
    apply hn
    exact mem_union_right _ (mem_biUnion.mpr ⟨(e,_),mem_product.mpr ⟨he',hh⟩,
      mem_filter.mpr ⟨hx,Prod.ext (congrFun hv' e.1).symm (congrFun hv' e.2).symm⟩⟩)

variable [Fintype I]

/-- B.3.4.5. A common word avoiding all prescribed bad events. The
tuple dimension enters only through the length needed for doubling. -/
theorem Routes.avoid (h : Routes A R b p d J L f)
    (hk : 0 < K) (hsize : Fintype.card Q ^ Fintype.card I ≤ 2 ^ K)
    (hroom : (K+1) * L ≤ J)
    (i : I) (hi : Eligible A R d P i) (C : Finset Q)
    (E : Finset (I × I)) (B : Finset (Q × Q))
    (he : ∀ e ∈ E, Eligible A R d P e.1)
    (hs : ∀ e ∈ E, A.Separated (q e.1) (q e.2) (3 * J))
    (hscore : 2 * C.card * (f + 1) + 2 * E.card * B.card < R.card * (f + 1)) :
    ∃ v : List α, v.length ≤ J ∧ P (move A q v) ∧
      A.evalFrom (q i) v ∉ C ∧
      ∀ e ∈ E, (A.evalFrom (q e.1) v, A.evalFrom (q e.2) v) ∉ B := by
  obtain ⟨u,hu,ht,_⟩ := h.single (q i)
  obtain ⟨x⟩ := h.seed.to_subtype
  have hp : P (move A q (u x ++ d)) := by
    rw [move_append]
    apply hi
    change A.evalFrom (q i) (u x) ∈ R
    rw [ht]
    exact x.property
  obtain ⟨X⟩ := exists_plateau hk hsize hroom ⟨_,hu x,hp⟩
  exact X.avoid h i hi C E B he hs hscore

end Cerny.Phase.Tuple
