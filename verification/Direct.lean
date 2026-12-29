import Cerny.Theorems
import Mathlib.Data.List.OfFn

/-!
# Direct verification of the unrestricted little-o statement

This checker uses a transition function on an arbitrary finite type and
the list fold itself. The alphabet may be infinite. For any given reset word,
its positions suffice as a finite alphabet, so the new word can be chosen
entirely from its letters. The only numerical input to this construction
is the universe-zero instance of the proved word theorem.
-/

namespace Direct

universe u v

theorem short_reset :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ (Q : Type v) [Finite Q], N ≤ Nat.card Q →
        ∀ (ι : Type u) (δ : Q → ι → Q) (r : List ι),
          (∀ x y : Q, r.foldl δ x = r.foldl δ y) →
          ∃ w : List ι, (w.length : ℝ) < ε * (Nat.card Q : ℝ)^3 ∧
            (∀ a ∈ w, a ∈ r) ∧ ∃ z : Q, ∀ x : Q, w.foldl δ x = z := by
  intro ε hε
  obtain ⟨N, hn⟩ := Cerny.exists_short_reset.{0} (ε/2) (half_pos hε)
  refine ⟨N+1, ?_⟩
  intro Q _ hQ ι δ r hr
  let _ := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card] at hQ ⊢
  have hpos : 0 < Fintype.card Q := (Nat.succ_pos N).trans_le hQ
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hpos
  let e := Fintype.equivFin Q
  let A : DFA (Fin r.length) (Fin (Fintype.card Q)) :=
    ⟨fun i j => e (δ (e.symm i) (r.get j)), e x₀, ∅⟩
  have lift (w : List (Fin r.length)) (x : Q) :
      A.evalFrom (e x) w = e ((w.map r.get).foldl δ x) := by
    induction w generalizing x with
    | nil => rfl
    | cons i w ih =>
      rw [DFA.evalFrom_cons,List.map_cons,List.foldl_cons]
      change A.evalFrom (e (δ (e.symm (e x)) (r.get i))) w = _
      rw [e.symm_apply_apply,ih]
  have hs : ∃ w, ∀ i j, A.evalFrom i w = A.evalFrom j w := by
    refine ⟨List.ofFn id, ?_⟩
    intro i j
    obtain ⟨x,rfl⟩ := e.surjective i
    obtain ⟨y,rfl⟩ := e.surjective j
    rw [lift,lift,List.map_ofFn,Function.comp_id,List.ofFn_get,hr x y]
  obtain ⟨w,hw,he⟩ := hn _ (Nat.le_of_succ_le hQ) _ A hs
  refine ⟨w.map r.get, ?_, ?_, (w.map r.get).foldl δ x₀, ?_⟩
  · rw [List.length_map]
    have hp : 0 < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr hpos
    exact hw.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (pow_pos hp 3))
  · intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact List.get_mem r i
  intro x
  exact e.injective ((lift w x).symm.trans ((he (e x) (e x₀)).trans (lift w x₀)))

end Direct

#print axioms Cerny.uniformSubcubic
#print axioms Cerny.exists_short_reset
#print axioms Direct.short_reset
