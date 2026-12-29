module

public import Cerny.PhaseSignal

/-!
# B.3.6. Test II

For each proposed set of marks, the columns are fixed simultaneously for
all protected endpoints. Invalid sets and unused labels receive zero columns.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Lists.Budget

open Finset Game

variable {α Q : Type*} [DecidableEq Q] [Fintype Q] {A : DFA α Q}
    {H j W : ℕ} {d w : List α} {E : ℝ}
    (U : Budget A (A.fullImage w) d H j)

def Loss (W : ℕ) (E : ℝ) : Prop :=
  ∀ v : List α, v.length ≤ W → ∀ a : List α, a.length ≤ U.J →
    (A.rank w : ℝ) - (A.act (A.fullImage w) (v ++ d ++ a ++ w)).card ≤ E

lemma energy_zero : ∑ _ : Q, (0 : ℝ) ^ 2 ≤ U.energy := by
  simp only [zero_pow (by decide : 2 ≠ 0), sum_const_zero, energy]
  positivity

theorem group_columns (hc : U.Cap w)
    (hs : ∀ y, (A.hits (A.fullImage U.c) w {y}).card ≤ U.B)
    (hloss : U.Loss W E) (S : BoundedSets Q j) :
    ∃ J : Q → Q → ℝ, (∀ x, ∑ y, J x y ^ 2 ≤ U.energy) ∧
      ∀ v : List α, v.length ≤ W →
      A.Protected (A.act (A.fullImage w) v ∪ S.val) H →
      ∑ x ∈ S.val, |flag (x ∈ A.act (A.fullImage w) v) +
        (∑ y ∈ A.act (A.fullImage w) (v ++ d), J x y) - 1| ≤ 2 * E := by
  let Y := compatible A S.val H
  by_cases ht : A.Protected S.val H
  · have hj : (A.act S.val d).card ≤ j := (A.card_act_le _ _).trans S.property
    have hp (x : Q) (hx : x ∈ A.act S.val d) :
        A.Private (A.act Y d) x (3 * U.J) := by
      obtain ⟨a,ha,rfl⟩ := A.mem_act.mp hx
      exact (private_compatible ht ha).transport U.safe
    obtain ⟨X⟩ := U.group hc (A.act_subset_fullImage Y d) hj hp hs
    let J (x : Q) := if x ∈ S.val then X.noise U.draws (A.evalFrom x d) else (0 : Q → ℝ)
    refine ⟨J, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ S.val
      · simp only [J, ite_eq_left hx]
        exact X.energy U.draws (U.restrict hc (A.act_subset_fullImage _ _))
          (A.mem_act.mpr ⟨x,hx,rfl⟩)
      · simp only [J, ite_eq_right hx, Pi.zero_apply]
        exact U.energy_zero
    · intro v hv hv'
      let V := A.act (A.fullImage w) v
      have h (i : Fin U.M) :
          (A.rank w : ℝ) - (A.act V (d ++ (X.G i ++ w))).card ≤ E := by
        unfold V
        rw [← DFA.act_append]
        simpa only [List.append_assoc] using hloss v hv _ (X.len i)
      rw [DFA.act_append]
      apply le_trans _ (X.total_signal U.draws hv' (subset_compatible hv') (by
        have := U.safe; omega) (A.card_act_le _ _) h)
      apply sum_le_sum
      intro x hx
      simp only [J, ite_eq_left hx, le_refl]
  · refine ⟨fun _ _ => 0, fun _ => U.energy_zero, ?_⟩
    exact fun _ _ h => (ht (h.restrict subset_union_right)).elim

/-- B.3.6.2. A fixed family of private residual columns, with total
deviation at most twice the priced terminal loss. -/
theorem group_test (hc : U.Cap w)
    (hs : ∀ y, (A.hits (A.fullImage U.c) w {y}).card ≤ U.B)
    (hloss : U.Loss W E) :
    Nonempty (GroupTest A (A.fullImage w) d H j W U.energy (2 * E)) := by
  choose J he hh using U.group_columns hc hs hloss
  exact ⟨⟨J,he,hh⟩⟩

end Cerny.Phase.Lists.Budget
