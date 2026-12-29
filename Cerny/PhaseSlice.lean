module

public import Cerny.PhaseTuples

/-!
# B.3.4. Counting slices of a tuple family
-/

@[expose] public section

namespace Cerny.Phase.Tuple

open Finset

variable {I α Q Ω : Type*} {A : DFA α Q} {q : I → Q}
    {P : (I → Q) → Prop} {L J : ℕ} [Fintype Ω]

/-- A valid family, indexed by an arbitrary finite type and kept
distinct through every continuation, can be counted without choosing
a separate inverse of the reaching map. -/
theorem Plateau.count (X : Plateau A q P L J) (f : Ω → I → Q)
    (hp : ∀ i, P (f i))
    (hr : ∀ i, ∃ w : List α, w.length ≤ X.cost + L ∧ move A q w = f i)
    (hs : ∀ v : List α, v.length ≤ J - (X.cost + L) →
      Function.Injective (fun i => move A (f i) v)) :
    Fintype.card Ω ≤ 2 * X.F.card := by
  classical
  have hf : Function.Injective f := by
    intro i j he
    exact hs [] (Nat.zero_le _) (by simp [he])
  rw [← card_univ, ← card_image_of_injective univ hf]
  apply X.ceiling
  constructor
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hp i
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hr i
  · intro v hv x hx y hy he
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact congrArg f (hs v hv he)

/-- B.3.4.2. Extend each tuple in a slice by every command. Different
commands are separated on the designated coordinates. For the same
command the old continuation reserve applies to both tuples. -/
theorem Plateau.slice (X : Plateau A q P L J) (S : Finset (I → Q)) (hS : S ⊆ X.F)
    (u : Ω → List α) (hu : ∀ i, (u i).length ≤ L)
    (hp : ∀ x ∈ S, ∀ i, P (move A x (u i)))
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∀ i j, ∀ v : List α, v.length ≤ J →
      move A x (u i ++ v) = move A y (u j ++ v) → i = j) :
    S.card * Fintype.card Ω ≤ 2 * X.F.card := by
  let f (z : ↥S × Ω) := move A z.1.val (u z.2)
  have hc : Fintype.card (↥S × Ω) = S.card * Fintype.card Ω := by
    rw [Fintype.card_prod, Fintype.card_coe]
  rw [← hc]
  apply X.count f
  · exact fun z => hp _ z.1.property _
  · intro z
    obtain ⟨v, hv, he⟩ := X.family.reaches _ (hS z.1.property)
    refine ⟨v ++ u z.2, ?_, ?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add hv (hu _)
    · rw [move_append, he]
  · intro v hv
    rintro ⟨x,i⟩ ⟨y,j'⟩ he
    change move A (move A x.val (u i)) v = move A (move A y.val (u j')) v at he
    rw [← move_append, ← move_append] at he
    have heq := hs _ x.property _ y.property _ _ v (hv.trans (Nat.sub_le _ _)) he
    subst j'
    have hu' : (u i ++ v).length ≤ J - X.cost := by
      rw [List.length_append]
      have := hu i
      have := X.room
      omega
    exact Prod.ext (Subtype.ext (X.family.safe _ hu' (hS x.property) (hS y.property) he)) rfl

end Cerny.Phase.Tuple
