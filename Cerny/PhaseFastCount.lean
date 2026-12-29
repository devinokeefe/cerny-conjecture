module

public import Cerny.FanCounting

/-!
# Fast pair mixing, 1. Reverse counting with averaged multiplicity

The terminal transformation z and the suffix v are fixed *before*
averaging over the current test. The same inductive upper bound applies
to all earlier histories after any compatible command is exposed.
-/

@[expose] public section

namespace Cerny.BranchRule

variable {α T G : Type*} {s L : ℕ} (B : BranchRule α T s L)
    [Fintype T] (p : FiniteLaw T)

/-- An average over fresh tests for each fixed terminal value and suffix. -/
def MeanReverse (read : List α → G) (J : ℕ) (K : ℝ) (Z : Finset G) : Prop :=
  ∀ z ∈ Z, ∀ v : List α, v.length ≤ J * L →
    ∃ C : T → ℝ, p.mean C ≤ K ∧ ∀ t, ∃ U : Finset (List α),
      (U.card : ℝ) ≤ C t ∧ (∀ u ∈ U, u.length ≤ L) ∧
      ∀ w, flag (B.bad t w) * (∑ i, flag (read (w ++ B.step t w i ++ v) = z)) ≤
        ∑ u ∈ U, flag (read (w ++ u ++ v) = z)

/-- FP1.1. The bound concerns unconditioned weight at a specified z.
No conditional independence given the terminal observation is used. -/
theorem mean_reverse_upper {J : ℕ} {K : ℝ} {read : List α → G} {Z : Finset G}
    (hr : B.MeanReverse p read J K Z) (hk : 0 ≤ K)
    (j : ℕ) (z : G) (hz : z ∈ Z) (v : List α)
    (hv : v.length + j * L ≤ J * L) :
    B.weight p j (fun w => flag (read (w ++ v) = z)) ≤ K ^ j := by
  induction j generalizing v with
  | zero => rw [weight_zero, pow_zero]; exact flag_le_one _
  | succ j ih =>
    rw [weight_succ, weight_mean]
    obtain ⟨C, hc, hU⟩ := hr z hz v (by omega)
    apply le_trans (b := p.mean (fun t => C t * K ^ j))
    swap
    · rw [p.mean_mul, pow_succ']
      exact mul_le_mul_of_nonneg_right hc (pow_nonneg hk _)
    apply p.mean_mono
    intro t
    obtain ⟨U, hu, hlen, hdom⟩ := hU t
    refine (B.weight_mono p j (fun w _ => hdom w)).trans ?_
    rw [B.weight_sum]
    have hu' (u : List α) (h : u ∈ U) :
        B.weight p j (fun w => flag (read (w ++ u ++ v) = z)) ≤ K ^ j := by
      simp only [List.append_assoc]
      apply ih
      rw [List.length_append]
      rw [Nat.succ_mul] at hv
      have := hlen _ h
      omega
    refine (Finset.sum_le_sum hu').trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hu (pow_nonneg hk _)

/-- FP1.2. A response to every prior on tests. -/
theorem mean_response {J : ℕ} {K : ℝ} {read : List α → G} {ε : ℝ} {Z : Finset G}
    (hr : B.MeanReverse p read J K Z) (hk : 0 ≤ K)
    (hread : ∀ w : List α, w.length ≤ J * L → read w ∈ Z)
    (hε : 0 ≤ ε) (hgap : Z.card * K ^ J < (ε * s)^J) :
    ∃ w : List α, w.length ≤ J * L ∧ p.prob (fun t => B.bad t w) < ε := by
  by_contra hn
  have hl := B.forward_lower p (J := J) hε
    (fun w hw => le_of_not_gt (fun h => hn ⟨w, hw, h⟩))
  apply (not_lt_of_ge (hl.trans ?_)) hgap
  have hcover (w : List α) (hw : w.length ≤ J * L) :
      (1 : ℝ) ≤ ∑ z ∈ Z, flag (read w = z) := by
    have he := Finset.single_le_sum (f := fun z => flag (read w = z))
      (fun _ _ => flag_nonneg _) (hread w hw)
    rwa [flag_of_true rfl] at he
  refine (B.weight_mono p J hcover).trans ?_
  rw [weight_sum]
  have hupper (z : G) (hz : z ∈ Z) :
      B.weight p J (fun w => flag (read w = z)) ≤ K ^ J := by
    simpa using B.mean_reverse_upper p hr hk J z hz [] (by simp)
  exact (Finset.sum_le_sum (s := Z) fun z hz => hupper z hz).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])

end Cerny.BranchRule
