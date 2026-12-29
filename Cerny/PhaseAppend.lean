module

public import Cerny.PhaseBatch
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# B.3.5. Adding the next collision list
-/

@[expose] public section

namespace Cerny.Phase.Lists

open Finset

variable {α Q : Type*} [DecidableEq Q] {A : DFA α Q}
    {T Y : Finset Q} {J N M t : ℕ} {u : List α} {P : List α → Prop}

namespace Batch

variable (X : Batch A T Y u P J t)

include X in
theorem extend (h : Supply A T Y u P J N M) (ht : t < M) :
    Nonempty (Batch A T Y u P J (t+1)) := by
  obtain ⟨w, hw, hp, he⟩ :=
    h.choose X.requests (X.requests_bound h ht.le) (X.requests_valid h.sub)
  have hi : Set.InjOn (fun x => A.evalFrom x (w ++ u)) ↑T := by
    intro x hx y hy heq
    by_contra hn
    apply he (x,y) _ heq
    exact X.mem_requests.mpr ⟨hx,mem_union_left _ (mem_erase.mpr ⟨Ne.symm hn,hy⟩)⟩
  have hd (x : Q) (hx : x ∈ T) (i : Fin t) :
      Disjoint (rivals A Y (w ++ u) x) (rivals A Y (X.G i ++ u) x) := by
    apply disjoint_left.mpr
    intro y hy hy'
    apply he (x,y) _ (mem_rivals.mp hy).2.2.symm
    exact X.mem_requests.mpr ⟨hx,mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hy'⟩)⟩
  let G : Fin (t+1) → List α := Fin.cons w X.G
  have hzero : G 0 = w := by simp [G]
  have hsucc (i : Fin t) : G i.succ = X.G i := by simp [G]
  refine ⟨⟨G, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [hzero]; exact hw
    | succ i => rw [hsucc]; exact X.len i
  · intro i
    cases i using Fin.cases with
    | zero => rw [hzero]; exact hp
    | succ i => rw [hsucc]; exact X.valid i
  · intro i
    cases i using Fin.cases with
    | zero => rw [hzero]; exact hi
    | succ i => rw [hsucc]; exact X.inj i
  · intro x hx i l hne
    cases i using Fin.cases with
    | zero =>
      cases l using Fin.cases with
      | zero => exact (hne rfl).elim
      | succ l => rw [hzero,hsucc]; exact hd x hx l
    | succ i =>
      cases l using Fin.cases with
      | zero => rw [hzero,hsucc]; exact (hd x hx i).symm
      | succ l =>
        rw [hsucc,hsucc]
        exact X.disjoint x hx i l (fun e => hne (congrArg Fin.succ e))

end Batch

/-- B.3.5.1. Iteration for any prescribed batch size M, with no losses
from previously treated targets or choices. -/
theorem Supply.batch (h : Supply A T Y u P J N M) : Nonempty (Batch A T Y u P J M) := by
  have hx (t : ℕ) (ht : t ≤ M) : Nonempty (Batch A T Y u P J t) := by
    induction t with
    | zero =>
      exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩⟩
    | succ t ih =>
      obtain ⟨X⟩ := ih (by omega)
      exact X.extend h ht
  exact hx M le_rfl

end Cerny.Phase.Lists
