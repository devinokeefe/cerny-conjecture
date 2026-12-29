module

public import Cerny.PhaseBundle

/-!
# B.3.4. Point-count estimates for protected tuples
-/

@[expose] public section

namespace Cerny.Phase.Tuple

open Finset

variable {α Q I : Type*} [Fintype Q] [DecidableEq Q] {A : DFA α Q}
    {R : Finset Q} {b d : List α} {p : Q} {f J L : ℕ}
    {q : I → Q} {P : (I → Q) → Prop}

/-- Routing coordinate i into R ensures the imposed property after d. -/
def Eligible (A : DFA α Q) (R : Finset Q) (d : List α)
    (P : (I → Q) → Prop) (i : I) : Prop :=
  ∀ x : I → Q, x i ∈ R → P (move A x d)

namespace Plateau

variable (X : Plateau A q P L J) (h : Routes A R b p d J L f)

def atom (i : I) (a : Q) : Finset (I → Q) := X.F.filter (fun x => x i = a)

def joint (e : I × I) (a : Q × Q) : Finset (I → Q) :=
  X.F.filter (fun x => (x e.1, x e.2) = a)

include h

theorem atom_count (i : I) (hi : Eligible A R d P i) (a : Q) :
    (X.atom i a).card * R.card ≤ 2 * X.F.card := by
  obtain ⟨u, hu, he, hs⟩ := h.single a
  rw [← Fintype.card_coe R]
  apply X.slice _ (filter_subset _ _) (fun z => u z ++ d) hu
  · intro x hx z
    rw [move_append]
    apply hi
    change A.evalFrom (x i) (u z) ∈ R
    rw [(mem_filter.mp hx).2, he]
    exact z.property
  · intro x hx y hy z t v hv hv'
    apply hs z t v hv
    simpa only [move, (mem_filter.mp hx).2, (mem_filter.mp hy).2] using congrFun hv' i

/-- B.3.4.4. The designated pair starts with 3J separation. Even at the
chosen plateau it retains 2J separation and hence the whole routed fan. -/
theorem joint_count (e : I × I) (he : Eligible A R d P e.1)
    (hsep : A.Separated (q e.1) (q e.2) (3 * J)) (z : Q × Q) :
    (X.joint e z).card * (R.card * (f + 1)) ≤ 2 * X.F.card := by
  by_cases hn : (X.joint e z).Nonempty
  · obtain ⟨x, hx⟩ := hn
    have hx' := mem_filter.mp hx
    obtain ⟨w, hw, hw'⟩ := X.family.reaches _ hx'.1
    have hxy : A.Separated z.1 z.2 (2 * J) := by
      rw [← hx'.2, ← hw']
      apply hsep.transport
      have := X.room
      omega
    obtain ⟨u, hu, ht, hs⟩ := h.pair hxy
    have hc : Fintype.card (↥R × Fin (f + 1)) = R.card * (f + 1) := by simp
    rw [← hc]
    apply X.slice _ (filter_subset _ _) (fun t => u t ++ d) hu
    · intro y hy t
      rw [move_append]
      apply he
      change A.evalFrom (y e.1) (u t) ∈ R
      have hy' : y e.1 = z.1 := congrArg Prod.fst (mem_filter.mp hy).2
      rw [hy', ht]
      exact t.1.property
    · intro y hy y' hy' i l v hv heq
      have hy₁ : y e.1 = z.1 := congrArg Prod.fst (mem_filter.mp hy).2
      have hy₂ : y e.2 = z.2 := congrArg Prod.snd (mem_filter.mp hy).2
      have hy₃ : y' e.1 = z.1 := congrArg Prod.fst (mem_filter.mp hy').2
      have hy₄ : y' e.2 = z.2 := congrArg Prod.snd (mem_filter.mp hy').2
      apply hs i l v hv
      · simpa only [move, hy₁, hy₃] using congrFun heq e.1
      · simpa only [move, hy₂, hy₄] using congrFun heq e.2
  · simp [not_nonempty_iff_eq_empty.mp hn]

end Plateau

end Cerny.Phase.Tuple
