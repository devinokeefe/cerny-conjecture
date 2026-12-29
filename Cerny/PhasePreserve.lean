module

public import Cerny.PhaseAvoid
public import Cerny.RecordsCounts

/-!
# B.3.4. Avoiding terminal collisions

Only the first output of an ordered pair needs to lie in the set S
with bounded terminal fibres. This covers a fixed root routed into R
and arbitrary pairs compressed into one common full image.
-/

@[expose] public section

namespace Cerny.Phase.Tuple

open Finset

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] {A : DFA α Q}
    {R S : Finset Q} {b d : List α} {p : Q} {f J L K B : ℕ}

theorem collision_relation (u : List α) (hc : ∀ y, (A.hits S u {y}).card ≤ B) :
    ∃ E : Finset (Q × Q), E.card ≤ Fintype.card Q * B ∧
      ∀ x ∈ S, ∀ y, A.evalFrom x u = A.evalFrom y u → (x,y) ∈ E := by
  let D (y : Q) := (A.hits S u {A.evalFrom y u}).image fun x => (x,y)
  refine ⟨univ.biUnion D, ?_, ?_⟩
  · have h (y : Q) (_ : y ∈ univ) : (D y).card ≤ B :=
      card_image_le.trans (hc _)
    exact card_biUnion_le.trans (by simpa using sum_le_sum h)
  · intro x hx y he
    exact mem_biUnion.mpr ⟨y, mem_univ _, mem_image.mpr
      ⟨x, A.mem_hits.mpr ⟨hx, mem_singleton.mpr he⟩, rfl⟩⟩

def labels (x : Q) (E : Finset (Q × Q)) :=
  insert x (E.image Prod.fst ∪ E.image Prod.snd)

omit [Fintype Q] in
lemma card_labels (x : Q) (E : Finset (Q × Q)) :
    (labels x E).card ≤ 2 * E.card + 1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right _ 1
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

/-- B.3.4.6. Deterministic terminal separation for either tuple mode. -/
theorem Routes.preserve (h : Routes A R b p d J L f)
    (x : Q) (C : Finset Q) (E : Finset (Q × Q)) (u : List α)
    (hk : 0 < K) (hsize : Fintype.card Q ^ (2 * E.card + 1) ≤ 2 ^ K)
    (hroom : (K+1) * L ≤ J)
    (hS : A.fullImage d ⊆ S ∨ (A.act R d ⊆ S ∧ ∀ e ∈ E, e.1 = x))
    (hc : ∀ y, (A.hits S u {y}).card ≤ B)
    (hs : ∀ e ∈ E, A.Separated e.1 e.2 (3 * J))
    (hscore : 2 * C.card * (f + 1) + 2 * E.card * (Fintype.card Q * B) <
      R.card * (f + 1)) :
    ∃ v : List α, v.length ≤ J ∧ A.evalFrom x v ∈ S ∧ A.evalFrom x v ∉ C ∧
      ∀ e ∈ E, A.evalFrom e.1 (v ++ u) ≠ A.evalFrom e.2 (v ++ u) := by
  classical
  let I := labels x E
  let i : I := ⟨x, mem_insert_self _ _⟩
  let a (e : E) : I := ⟨e.val.1, mem_insert_of_mem (mem_union_left _
    (mem_image_of_mem _ e.property))⟩
  let c (e : E) : I := ⟨e.val.2, mem_insert_of_mem (mem_union_right _
    (mem_image_of_mem _ e.property))⟩
  let D := E.attach.image (fun e => (a e,c e))
  let First (l : I) := l = i ∨ ∃ e : E, l = a e
  let P (y : I → Q) := ∀ l, First l → y l ∈ S
  have hel (l : I) (hl : First l) : Eligible A R d P l := by
    intro y hy k hk'
    rcases hS with hd | ⟨hd, hroot⟩
    · exact hd (A.mem_act.mpr ⟨y k, mem_univ _, rfl⟩)
    have hu (l : I) (hl : First l) : l = i := by
      rcases hl with he | ⟨e,rfl⟩
      · exact he
      · exact Subtype.ext (hroot _ e.property)
    have hu' := (hu k hk').trans (hu l hl).symm
    rw [hu']
    exact hd (A.mem_act.mpr ⟨_,hy,rfl⟩)
  have hn : Fintype.card Q ^ Fintype.card I ≤ 2 ^ K := by
    rw [Fintype.card_coe]
    exact (Nat.pow_le_pow_right A.card_pos (card_labels _ _)).trans hsize
  have he (l : ↥I × ↥I) (hl : l ∈ D) : Eligible A R d P l.1 := by
    obtain ⟨e, _, rfl⟩ := mem_image.mp hl
    exact hel _ (.inr ⟨e,rfl⟩)
  have hsep (l : ↥I × ↥I) (hl : l ∈ D) :
      A.Separated l.1.val l.2.val (3 * J) := by
    obtain ⟨e, _, rfl⟩ := mem_image.mp hl
    exact hs _ e.property
  obtain ⟨B',hb,hcol⟩ := collision_relation u hc
  have hd : D.card ≤ E.card := card_image_le.trans_eq card_attach
  have hsc : 2 * C.card * (f + 1) + 2 * D.card * B'.card < R.card * (f + 1) :=
    lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) hb) _) hscore
  obtain ⟨v, hv, hp, hv',he'⟩ :=
    h.avoid (q := Subtype.val) hk hn hroom i (hel i (.inl rfl)) C D B' he hsep hsc
  refine ⟨v,hv,hp i (.inl rfl),hv',?_⟩
  intro e heq hbad
  let l : E := ⟨e,heq⟩
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append] at hbad
  apply he' (a l, c l) (mem_image.mpr ⟨l,mem_attach _ _,rfl⟩)
  exact hcol _ (hp (a l) (.inr ⟨l,rfl⟩)) _ hbad

end Cerny.Phase.Tuple
