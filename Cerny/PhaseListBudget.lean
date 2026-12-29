module

public import Cerny.PhaseListEnergy

/-!
# B.3.5. Common finite budgets for the list constructions
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Lists

open Finset

variable {α Q : Type*} [DecidableEq Q] [Fintype Q] {A : DFA α Q}
    {R T Y : Finset Q} {H j : ℕ} {d : List α}

/-- d is the shared compression word. The second compression word c
is appended only inside the group construction. J bounds the selected
word length and H is the starting privacy horizon. -/
structure Budget (A : DFA α Q) (R : Finset Q) (d : List α) (H j : ℕ) where
  b : List α
  p : Q
  c : List α
  J : ℕ
  L : ℕ
  f : ℕ
  K : ℕ
  Z : ℕ
  B : ℕ
  M : ℕ
  N : ℕ
  routes : Tuple.Routes A R b p c J L f
  marks : 1 ≤ j
  steps : 0 < K
  draws : 0 < M
  safe : d.length + 3 * J ≤ H
  size : Fintype.card Q ^ (2 * Z + 1) ≤ 2 ^ K
  room : (K + 1) * L ≤ J
  score : 4 * Z * (Fintype.card Q * B) < R.card * (f + 1)
  load : j * (j + M * N) ≤ Z

namespace Budget

variable (U : Budget A R d H j)

def energy := (U.N : ℝ) / U.M

def Cap (u : List α) := ∀ v : List α, v.length ≤ U.J → ∀ y,
  (A.hits (A.fullImage d) (v ++ u) {y}).card ≤ U.N

lemma restrict {u : List α} (hc : U.Cap u) (hY : Y ⊆ A.fullImage d) :
    ∀ v : List α, v.length ≤ U.J → ∀ y, (A.hits Y (v ++ u) {y}).card ≤ U.N :=
  fun v hv y => (card_le_card (filter_subset_filter _ hY)).trans (hc v hv y)

lemma load_bound (ht : T.card ≤ j) : T.card * (T.card + U.M * U.N) ≤ U.Z :=
  (Nat.mul_le_mul ht (Nat.add_le_add_right ht _)).trans U.load

lemma score_bound {C : Finset Q} (hC : 4 * C.card ≤ R.card) :
    2 * C.card * (U.f + 1) + 2 * U.Z * (Fintype.card Q * U.B) <
      R.card * (U.f + 1) := by
  have h := Nat.mul_le_mul_right (U.f + 1) hC
  have hs := U.score
  rw [Nat.mul_assoc 4] at h
  rw [Nat.mul_assoc 4] at hs
  rw [Nat.mul_assoc 2, Nat.mul_assoc 2 U.Z]
  omega

lemma routes_empty : Tuple.Routes A R U.b U.p [] U.J U.L U.f where
  strong := U.routes.strong
  sync := U.routes.sync
  seed := U.routes.seed
  safe := U.routes.safe.mono (by simp)
  priv := U.routes.priv
  fit := by have := U.routes.fit; simp; omega
  short := U.routes.short

theorem individual {u : List α} (hc : U.Cap u) (hY : Y ⊆ A.fullImage d)
    {x : Q} (hx : A.Private Y x (3 * U.J))
    (hs : ∀ y, (A.hits R u {y}).card ≤ U.B)
    (C : Finset Q) (hC : 4 * C.card ≤ R.card) :
    Nonempty (Batch A {x} Y u (fun v => A.evalFrom x v ∈ R ∧ A.evalFrom x v ∉ C)
      U.J U.M) := by
  apply U.routes_empty.batch x C u U.steps U.size U.room _
    hs (U.score_bound hC) _ (U.restrict hc hY) (U.load_bound (by simpa using U.marks))
  · exact .inr ⟨by simp, fun _ hh => mem_singleton.mp hh⟩
  · intro a ha
    rwa [mem_singleton.mp ha]

theorem group {u : List α} (hc : U.Cap u) (hY : Y ⊆ A.fullImage d)
    (hT : T.card ≤ j) (ht : ∀ x ∈ T, A.Private Y x (3 * U.J))
    (hs : ∀ y, (A.hits (A.fullImage U.c) u {y}).card ≤ U.B) :
    Nonempty (Batch A T Y u (fun v =>
      A.evalFrom A.start v ∈ A.fullImage U.c ∧
      A.evalFrom A.start v ∉ (∅ : Finset Q)) U.J U.M) :=
  U.routes.batch A.start ∅ u U.steps U.size U.room (.inl Subset.rfl) hs
    (U.score_bound (by simp)) ht (U.restrict hc hY) (U.load_bound hT)

end Budget

end Cerny.Phase.Lists
