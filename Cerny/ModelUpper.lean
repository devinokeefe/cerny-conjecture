module

public import Cerny.ModelDisturb

/-!
# Common linear model (59)–(60). Upper estimate

The training groups, the coefficient assignment and the short spanning
family are fixed before averaging over the final test.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset Stat
open scoped Classical

variable {n K M J r : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {I Z : Finset (Fin n)} {a : List ι} {R : Draw ι}
    {W : Submodule ℚ (Fin n → ℚ)} {V : R.Ω → Submodule ℚ (Fin n → ℚ)}
    {E ε η δ : ℝ}

theorem Tuple.upper (t : Tuple A a R W V Z K E ε)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hI : Interpolated A W I R.law (fun j => R.word j ++ a) J δ) (hM : I.card ≤ M)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hη' : η < 1) (hfit : (3*δ/η)^r*n < 1) :
    R.law.mean (fun j => (projRank W (A.act I (R.word j ++ a)):ℝ)) ≤
      E + 2*r*M/(J+1:ℝ) + M*(ε+K*η) := by
  obtain ⟨α,hα,D,hD,he⟩ := hI.assign hδ hη hη' hfit
  obtain ⟨H,hH,hshort,hspan⟩ := column_menu hc hs t.positive hα
  let w := fun j => R.word j ++ a
  let Q (h : List ι) (j : R.Ω) :=
    ¬ ∀ b ∈ V j, ∑ x ∈ Z, b (A.evalFrom x (h ++ w j)) = 0
  let F (x : Fin n) (j : R.Ω) := Err A W α (w j) x ∉ D j
  let P (h : List ι) (j : R.Ω) := Q h j ∨ ∃ x ∈ Z, F (A.evalFrom x h) j
  have hP (h) (hh : h ∈ H) : R.law.prob (P h) ≤ ε+K*η := by
    apply (R.law.prob_or_le (Q h) (fun j => ∃ x ∈ Z, F (A.evalFrom x h) j)).trans
    apply add_le_add (t.success h (hshort h hh))
    apply (R.law.prob_exists_le_sum Z (fun x => F (A.evalFrom x h))).trans
    apply (sum_le_sum (s:=Z) fun x _ => he (A.evalFrom x h)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t.bounded) hη.le
  have hm (j) : (projRank W (A.act I (w j)):ℝ) ≤
      E + finrank ℚ (D j) + ∑ h ∈ H, flag (P h j) := by
    apply fresh_rank hspan (t.le j) (t.codim j) (fun h => P h j)
    intro h _ hh
    apply fresh_column (not_not.mp (fun hu => hh (Or.inl hu)))
    exact fun x hx => not_not.mp fun hu => hh (Or.inr ⟨x,hx,hu⟩)
  have hε : 0 ≤ ε := (R.law.prob_nonneg _).trans (t.success [] (by simp))
  apply (R.law.mean_mono hm).trans
  rw [FiniteLaw.mean_add, FiniteLaw.mean_add, FiniteLaw.mean_const,
    R.law.mean_sum H (fun h j => flag (P h j))]
  refine add_le_add (add_le_add le_rfl (hD.trans ?_)) ?_
  · gcongr
  · apply (sum_le_sum (s:=H) hP).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hH.trans hM)) (by positivity)

end Cerny.Model
