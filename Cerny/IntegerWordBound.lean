module

/-!
# A formulation using only Lean's core types

States and letters are numbered from zero. Reading a word from state i
means folding the transition function over its letters, starting at i.

For every positive integer d there is one threshold N for the state count.
Every synchronizing automaton above that threshold has a reset word of
length at most n³/d. The alphabet size k is chosen after N. This file has
no imports beyond the implicit Lean prelude.
-/

/-- The unrestricted subcubic bound, in natural numbers. -/
@[expose] public def Cerny.IntegerWordBound : Prop :=
  ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    ∀ (k : Nat) (δ : Fin n → Fin k → Fin n),
      (∃ r : List (Fin k), ∃ z : Fin n, ∀ x : Fin n, r.foldl δ x = z) →
        ∃ w : List (Fin k), d * w.length ≤ n ^ 3 ∧
          ∃ z : Fin n, ∀ x : Fin n, w.foldl δ x = z
