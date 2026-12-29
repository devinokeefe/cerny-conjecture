module

public import Cerny.PhaseStatMinimum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# S2. Expected rank with a linear charge
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat.Program

variable {ι σ : Type*} [DecidableEq σ] {A : DFA ι σ} {R : Finset σ}
    (M : Program A R) {p : ℝ} {S T : List (List ι)}

structure Optimal (p : ℝ) (S : List (List ι)) : Prop where
  allows : M.Allows S
  minimal : ∀ T, M.Allows T →
    M.rank S + p * charge M.b S ≤ M.rank T + p * charge M.b T

/-- S2.17. The charge of the empty list is zero, so a finite search
suffices for every positive slope. -/
theorem exists_optimal [Finite ι] (hp : 0 < p) : ∃ S, M.Optimal p S := by
  let f := fun S => M.rank S + p * charge M.b S
  let a := ⌊(R.card : ℝ) / p⌋₊
  obtain ⟨S, hs, _, hm⟩ := M.exists_least a f
  have h₀ : f S ≤ R.card := by
    simpa only [f, M.rank_nil, charge, Nat.cast_zero, mul_zero, add_zero] using
      hm [] M.allows_nil (Nat.zero_le _)
  refine ⟨S, hs, fun T ht => ?_⟩
  by_cases ha : charge M.b T ≤ a
  · exact hm T ht ha
  have hu : (R.card : ℝ) / p < charge M.b T := lt_of_not_ge (fun h => ha (Nat.le_floor h))
  have hr := (div_lt_iff₀ hp).mp hu
  exact h₀.trans (by linarith only [hr, M.rank_pos T])

variable {M}

namespace Optimal

variable (h : M.Optimal p S)

include h

theorem bound : p * charge M.b S ≤ R.card := by
  have h₀ := h.minimal [] M.allows_nil
  rw [M.rank_nil, charge, Nat.cast_zero, mul_zero, add_zero] at h₀
  linarith only [h₀, M.rank_pos S]

theorem append (ht : M.Allows T) :
    M.rank S - M.rank (S ++ T) ≤ p * charge M.b T := by
  have hx := h.minimal _ (h.allows.append ht)
  rw [charge_append, Nat.cast_add] at hx
  linarith only [hx]

theorem prepend (ht : M.Allows T) :
    M.rank S - M.rank (T ++ S) ≤ p * charge M.b T := by
  have hx := h.minimal _ (ht.append h.allows)
  rw [charge_append, Nat.cast_add] at hx
  linarith only [hx]

theorem compare [Finite ι] (hp : 0 ≤ p) (a : ℕ) :
    M.rank S + p * charge M.b S ≤ M.minimum a + p * a :=
  (h.minimal _ (M.best_allows a)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (M.best_cost a)) hp))

theorem rank_eq [Finite ι] (hp : 0 ≤ p) : M.rank S = M.minimum (charge M.b S) := by
  apply le_antisymm _ (M.minimum_le h.allows le_rfl)
  exact le_of_add_le_add_right (h.compare hp _)

end Optimal

end Cerny.Stat.Program
