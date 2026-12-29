module

public import Cerny.PhaseAppend

/-!
# B.3.5. Obtaining disjoint lists from the tuple bounds
-/

@[expose] public section

namespace Cerny.Phase.Tuple

open Finset Lists

variable {α Q : Type*} [DecidableEq Q] [Fintype Q] {A : DFA α Q}
    {R T Y S : Finset Q} {u b d : List α} {p : Q} {f J K L M N B Z : ℕ}

/-- B.3.5.2. Z bounds the number of ordered pairs requested in any
one application of tuple counting. The terminal witness u is fixed
throughout all M rounds. -/
theorem Routes.batch (h : Routes A R b p d J L f)
    (x : Q) (C : Finset Q) (u : List α)
    (hk : 0 < K) (hsize : Fintype.card Q ^ (2 * Z + 1) ≤ 2 ^ K)
    (hroom : (K+1) * L ≤ J)
    (hS : A.fullImage d ⊆ S ∨ (A.act R d ⊆ S ∧ ∀ a ∈ T, a = x))
    (hc : ∀ y, (A.hits S u {y}).card ≤ B)
    (hscore : 2 * C.card * (f + 1) + 2 * Z * (Fintype.card Q * B) <
      R.card * (f + 1))
    (hpriv : ∀ a ∈ T, A.Private Y a (3 * J))
    (hcap : ∀ v : List α, v.length ≤ J → ∀ y, (A.hits Y (v ++ u) {y}).card ≤ N)
    (hz : T.card * (T.card + M * N) ≤ Z) :
    Nonempty (Batch A T Y u (fun v => A.evalFrom x v ∈ S ∧ A.evalFrom x v ∉ C) J M) := by
  apply Supply.batch (N := N)
  refine ⟨fun a ha => (hpriv a ha).1, hcap, ?_⟩
  intro E he ha
  have he' := he.trans hz
  have hn : Fintype.card Q ^ (2 * E.card + 1) ≤ 2 ^ K :=
    (Nat.pow_le_pow_right A.card_pos (by omega : 2 * E.card + 1 ≤ 2 * Z + 1)).trans hsize
  have hS' : A.fullImage d ⊆ S ∨ (A.act R d ⊆ S ∧ ∀ e ∈ E, e.1 = x) :=
    hS.imp_right fun h₁ => ⟨h₁.1, fun e he => h₁.2 _ (ha e he).1⟩
  have hs (e : Q × Q) (hmem : e ∈ E) : A.Separated e.1 e.2 (3 * J) := by
    obtain ⟨ha,hb,hh⟩ := ha _ hmem
    exact fun w hw heq => hh ((hpriv _ ha).2 w hw _ hb heq.symm)
  obtain ⟨v,hv,hv',hv'',hs'⟩ := h.preserve x C E u hk hn hroom hS' hc hs
    (lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 he')) _) hscore)
  exact ⟨v,hv,⟨hv',hv''⟩,hs'⟩

end Cerny.Phase.Tuple
