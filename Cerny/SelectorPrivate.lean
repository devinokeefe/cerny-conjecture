module

public import Cerny.Basic

/-!
# Case B, Part 3.1. Protection and privacy

All budgets count physical letters. Transport through a word uses exactly
its length from the budget. Privacy only controls the merger distances
from the selected label and imposes no condition on other pairs.
-/

@[expose] public section

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} (A : DFA α σ)

/-- Private at budget L in S, including membership. -/
def Private (S : Finset σ) (x : σ) (L : ℕ) : Prop :=
  x ∈ S ∧ ∀ w : List α, w.length ≤ L →
    ∀ y ∈ S, A.evalFrom y w = A.evalFrom x w → y = x

variable {A} {S T : Finset σ} {x : σ} {L M : ℕ}

theorem Protected.mono (h : A.Protected S L) (hm : M ≤ L) : A.Protected S M :=
  fun w hw => h w (hw.trans hm)

theorem Protected.restrict (h : A.Protected S L) (ht : T ⊆ S) : A.Protected T L :=
  fun w hw => (h w hw).mono (Finset.coe_subset.mpr ht)

theorem Protected.private_of_mem (h : A.Protected S L) (hx : x ∈ S) : A.Private S x L :=
  ⟨hx, fun w hw _ hy he => h w hw hy hx he⟩

theorem Private.mono (h : A.Private S x L) (hm : M ≤ L) : A.Private S x M :=
  ⟨h.1, fun w hw => h.2 w (hw.trans hm)⟩

theorem Private.restrict (h : A.Private S x L) (ht : T ⊆ S) (hx : x ∈ T) :
    A.Private T x L :=
  ⟨hx, fun w hw y hy => h.2 w hw y (ht hy)⟩

variable [DecidableEq σ]

theorem Protected.transport (h : A.Protected S L) {v : List α}
    (hv : v.length + M ≤ L) : A.Protected (A.act S v) M := by
  intro w hw y hy z hz he
  obtain ⟨a, ha, rfl⟩ := A.mem_act.mp hy
  obtain ⟨b, hb, rfl⟩ := A.mem_act.mp hz
  have he' : A.evalFrom a (v ++ w) = A.evalFrom b (v ++ w) := by
    simp only [evalFrom_of_append, he]
  have heq : a = b := h _ (by rw [List.length_append]; omega) ha hb he'
  rw [heq]

theorem Private.transport (h : A.Private S x L) {v : List α}
    (hv : v.length + M ≤ L) : A.Private (A.act S v) (A.evalFrom x v) M := by
  refine ⟨A.mem_act.mpr ⟨x, h.1, rfl⟩, ?_⟩
  intro w hw y hy he
  obtain ⟨a, ha, rfl⟩ := A.mem_act.mp hy
  have he' : A.evalFrom a (v ++ w) = A.evalFrom x (v ++ w) := by
    simp only [evalFrom_of_append, he]
  have heq := h.2 _ (by rw [List.length_append]; omega) a ha he'
  rw [heq]

theorem Protected.insert_private (h : A.Protected S L) (ht : S ⊆ T)
    (hx : A.Private T x L) : A.Protected (insert x S) L := by
  intro w hw y hy z hz he
  rcases Finset.mem_insert.mp hy with hxy | hyS
  · subst y
    rcases Finset.mem_insert.mp hz with hxz | hzS
    · exact hxz.symm
    exact (hx.2 _ hw z (ht hzS) he.symm).symm
  rcases Finset.mem_insert.mp hz with hxz | hzS
  · subst z
    exact hx.2 _ hw y (ht hyS) he
  exact h w hw hyS hzS he

end DFA
