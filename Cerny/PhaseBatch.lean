module

public import Cerny.PhasePreserve

/-!
# B.3.5. A common construction of disjoint lists for the two tests

An iteration avoids all previous rivals at each marked label and also
keeps the marked labels distinct. A single marked label, with a
good-cell constraint, gives the first test directly.
-/

@[expose] public section

namespace Cerny.Phase.Lists

open Finset

variable {α Q : Type*} [DecidableEq Q] {A : DFA α Q}
    {T Y : Finset Q} {J N M t : ℕ} {u : List α} {P : List α → Prop}

def rivals (A : DFA α Q) (Y : Finset Q) (w : List α) (x : Q) :=
  (A.hits Y w {A.evalFrom x w}).erase x

@[simp] lemma mem_rivals {x y : Q} {w : List α} :
    y ∈ rivals A Y w x ↔ y ≠ x ∧ y ∈ Y ∧ A.evalFrom y w = A.evalFrom x w := by
  simp [rivals]

/-- At each target the rival sets of two different indices are disjoint. -/
structure Batch (A : DFA α Q) (T Y : Finset Q) (u : List α)
    (P : List α → Prop) (J t : ℕ) where
  G : Fin t → List α
  len : ∀ i, (G i).length ≤ J
  valid : ∀ i, P (G i)
  inj : ∀ i, Set.InjOn (fun x => A.evalFrom x (G i ++ u)) ↑T
  disjoint : ∀ x ∈ T, ∀ i l, i ≠ l →
    Disjoint (rivals A Y (G i ++ u) x) (rivals A Y (G l ++ u) x)

structure Supply (A : DFA α Q) (T Y : Finset Q) (u : List α)
    (P : List α → Prop) (J N M : ℕ) : Prop where
  sub : T ⊆ Y
  cap : ∀ w : List α, w.length ≤ J → ∀ z, (A.hits Y (w ++ u) {z}).card ≤ N
  choose : ∀ E : Finset (Q × Q), E.card ≤ T.card * (T.card + M * N) →
    (∀ e ∈ E, e.1 ∈ T ∧ e.2 ∈ Y ∧ e.2 ≠ e.1) →
      ∃ w : List α, w.length ≤ J ∧ P w ∧
        ∀ e ∈ E, A.evalFrom e.1 (w ++ u) ≠ A.evalFrom e.2 (w ++ u)

namespace Batch

variable (X : Batch A T Y u P J t)

def rivalsAt (i : Fin t) (x : Q) := rivals A Y (X.G i ++ u) x

def avoidAt (x : Q) :=
  (T.erase x) ∪ univ.biUnion (fun i => X.rivalsAt i x)

def requests := T.biUnion (fun x => (X.avoidAt x).image (Prod.mk x))

theorem mem_requests {x y : Q} :
    (x,y) ∈ X.requests ↔ x ∈ T ∧ y ∈ X.avoidAt x := by
  constructor
  · intro h
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp h
    obtain ⟨t,ht,he⟩ := mem_image.mp h
    cases he
    exact ⟨hz,ht⟩
  · rintro ⟨hx,hy⟩
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,hy,rfl⟩⟩

lemma card_at (h : Supply A T Y u P J N M) (i : Fin t) (x : Q) :
    (X.rivalsAt i x).card ≤ N :=
  card_erase_le.trans (h.cap _ (X.len i) _)

lemma requests_bound (h : Supply A T Y u P J N M) (ht : t ≤ M) :
    X.requests.card ≤ T.card * (T.card + M * N) := by
  have hf (x : Q) : (univ.biUnion (fun i => X.rivalsAt i x)).card ≤ t * N := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := univ) fun i _ => X.card_at h i x
  have he (x : Q) : ((X.avoidAt x).image (Prod.mk x)).card ≤ T.card + M * N :=
    card_image_le.trans ((card_union_le _ _).trans
      (Nat.add_le_add card_erase_le ((hf x).trans (Nat.mul_le_mul_right _ ht))))
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := T) (fun x _ => he x)

lemma requests_valid (h : T ⊆ Y) (e : Q × Q) (he : e ∈ X.requests) :
    e.1 ∈ T ∧ e.2 ∈ Y ∧ e.2 ≠ e.1 := by
  obtain ⟨hx,hy⟩ := X.mem_requests.mp he
  refine ⟨hx,?_⟩
  rcases mem_union.mp hy with hy | hy
  · exact ⟨h (mem_erase.mp hy).2,(mem_erase.mp hy).1⟩
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hy
  have hm := mem_rivals.mp hi
  exact ⟨hm.2.1,hm.1⟩

end Batch

end Cerny.Phase.Lists
