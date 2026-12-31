module

public import Cerny.Main
public import Mathlib.Data.List.OfFn
import Lean

/-!
# Direct verification of the unrestricted little-o statement

This checker uses a transition function on an arbitrary finite type and
the list fold itself. The alphabet may be infinite. For any given reset word,
its positions suffice as a finite alphabet, so the new word can be chosen
entirely from its letters. The only numerical input to this construction
is the finite-state word theorem, applied to the alphabet of positions.
-/

public section

namespace Direct

universe u v

/-- Any reset word can be replaced by a sufficiently short one using
only letters that occur in it. The threshold is uniform in all the data. -/
theorem short_reset :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ (Q : Type v) [Finite Q], N ≤ Nat.card Q →
        ∀ (ι : Type u) (δ : Q → ι → Q) (r : List ι),
          (∀ x y : Q, r.foldl δ x = r.foldl δ y) →
          ∃ w : List ι, (w.length : ℝ) < ε * (Nat.card Q : ℝ) ^ 3 ∧
            (∀ a ∈ w, a ∈ r) ∧ ∃ z : Q, ∀ x : Q, w.foldl δ x = z := by
  intro ε hε
  obtain ⟨N, hn⟩ := Cerny.exists_short_reset_finite.{0, v} (ε / 2) (half_pos hε)
  refine ⟨N + 1, ?_⟩
  intro Q _ hQ ι δ r hr
  let _ := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card] at hQ ⊢
  have hpos : 0 < Fintype.card Q := (Nat.succ_pos N).trans_le hQ
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hpos
  -- Positions in r form a finite alphabet, without any enumeration of Q.
  let original : DFA ι Q := ⟨δ, x₀, ∅⟩
  let A := original.comap r.get
  have hs : A.Synchronizing := by
    refine ⟨List.ofFn id, ?_⟩
    intro x y
    simp only [A, DFA.evalFrom_comap, List.map_ofFn, Function.comp_id, List.ofFn_get]
    exact hr x y
  obtain ⟨w, he, hw⟩ := hn Q (Nat.le_of_succ_le hQ) _ A hs
  refine ⟨w.map r.get, ?_, ?_, (w.map r.get).foldl δ x₀, ?_⟩
  · rw [List.length_map]
    have hp : 0 < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr hpos
    exact hw.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (pow_pos hp 3))
  · intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact List.get_mem r i
  intro x
  have eq := he x x₀
  simp only [A, DFA.evalFrom_comap] at eq
  exact eq

end Direct

end

-- The direct proof lives outside the library. Check its transitive axioms
-- here, in addition to the audit of all library declarations.
open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in (← collectAxioms ``Direct.short_reset) do
    unless allowed.contains ax do
      throwError "Direct.short_reset depends on {ax}"

#print axioms Cerny.uniformSubcubic
#print axioms Cerny.uniformSubcubic_iff_integerWordBound
#print axioms Cerny.integerWordBound
#print axioms Cerny.exists_short_reset
#print axioms Cerny.exists_short_reset_finite
#print axioms Cerny.maxResetThreshold_attained
#print axioms Cerny.resetThreshold_le_max
#print axioms Cerny.uniformSubcubic_iff_max
#print axioms Cerny.maxResetThreshold_isLittleO
#print axioms Cerny.tendsto_maxResetThreshold_div_cube
#print axioms Cerny.limsup_maxResetThreshold_div_cube
#print axioms Direct.short_reset
