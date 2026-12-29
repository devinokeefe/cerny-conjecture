module

public import Cerny.PhaseRowanWeight

/-!
# Rowan. Entropy of the frozen integer array
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Finset Real
open scoped Classical

variable {n : ℕ} {I Ω : Type*} [Fintype I] [Fintype Ω]

/-- R5.1. The answers may be arbitrarily dependent. A product reference
law gives an upper bound using their total discrepancy probability. -/
theorem array_entropy (d : FiniteLaw Ω) (hn : 0 < n) (k : Fin (2*n + 1))
    (A : Ω → I → Fin (2*n + 1)) (hc : Fintype.card I ≤ n) :
    (d.transport A).entropy ≤
      1 + 2 * log (4 * (n : ℝ)) * ∑ i, d.prob (fun x => A x i ≠ k) := by
  let q := arrayLaw I (answerLaw hn k)
  have hq (x : I → Fin (2*n+1)) : 0 < q.wt x :=
    Finset.prod_pos fun _ _ => answer_pos hn k _
  have he := (d.transport A).entropy_test q (fun x _ => hq x) 0
  rw [zero_mul, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
    FiniteLaw.mean_transport] at he
  let r := 2 * log (4 * (n : ℝ))
  have hw (x : Ω) :
      -log (q.wt (A x)) ≤ 1 + r * ∑ i, flag (A x i ≠ k) := by
    unfold q arrayLaw
    simp only [Real.log_prod (f := fun i => (answerLaw hn k).wt (A x i))
      (fun i _ => (answer_pos hn k _).ne'), ← Finset.sum_neg_distrib]
    apply le_trans (Finset.sum_le_sum (s := univ) fun i _ => answer_cost hn k (A x i))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, ← mul_div_assoc, mul_one]
    exact add_le_add ((div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hc)) le_rfl
  apply (he.trans (d.mean_mono hw)).trans_eq
  rw [d.mean_add, d.mean_const, d.mul_mean, d.mean_sum univ
    (fun i x => flag (A x i ≠ k))]
  rfl

/-- R5.2. Encode bounded readings as a finite array. The nominal
answer k need not be in its alphabet. -/
theorem encode_answers (d : FiniteLaw Ω) (hn : 0 < n) (k : ℕ)
    (f : Ω → I → ℕ) (hc : Fintype.card I ≤ n)
    (hf : ∀ x i, f x i ≤ 2 * n) {M : ℝ} (hm : 0 ≤ M)
    (he : (∑ i, d.prob (fun x => f x i ≠ k)) ≤ 2 * M) :
    ∃ A : Ω → I → Fin (2*n + 1),
      (d.transport A).entropy ≤ 16 * (M + 1) * log (4 * (n : ℝ)) ∧
      ∀ i j, A i = A j → f i = f j := by
  let A := fun x i => (⟨f x i, Nat.lt_succ_of_le (hf x i)⟩ : Fin (2*n + 1))
  let k' : Fin (2*n + 1) := ⟨min k (2*n), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hcap : (∑ i, d.prob (fun x => A x i ≠ k')) ≤ 2 * M := by
    apply le_trans _ he
    apply Finset.sum_le_sum
    intro i _
    apply d.prob_mono
    intro x h h'
    apply h
    apply Fin.ext
    have hle := (hf x i)
    change f x i = min k (2 * n)
    rw [← h', min_eq_left hle]
  have hlog := log_four_ge hn
  have hpos : 0 ≤ log (4 * (n : ℝ)) := by linarith
  refine ⟨A, (array_entropy d hn k' A hc).trans ?_, ?_⟩
  · linarith only [hlog, mul_le_mul_of_nonneg_left hcap hpos, mul_nonneg hm hpos]
  · intro i j hij
    funext t
    exact congrArg Fin.val (congrFun hij t)

end Cerny.Rowan
