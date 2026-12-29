module

public import Cerny.PhaseBenchmark

/-!
# B.2. Averaged estimates at an approximate saddle

The estimates use the same two laws throughout. Bounds are explicit for
0 < ε ≤ 1. In particular the translation gap controls all cells and all
scales for each fixed translation.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset Real

variable {ι Ω R Q T I : Type*} [Fintype Ω] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype R] [Fintype I] {G : TerminalGame ι Ω R Q T} {E ε : ℝ}

structure Saddle (G : TerminalGame ι Ω R Q T) (I : Type*) [Fintype I] (E ε : ℝ) where
  σ : FiniteLaw (Transform G.A)
  ν : FiniteLaw I
  d : I → Action ι Q T
  V : ℝ
  benchmark : G.Benchmark
  one_le : 1 ≤ E
  tol : 0 < ε
  tol_le : ε ≤ 1
  low : 4 * (Fintype.card R : ℝ) - 5 ≤ V
  high : V ≤ 4 * (Fintype.card R : ℝ) + 12 * E ^ 2
  min_bound : ∀ i, V - ε ≤ σ.mean (G.payoff i)
  max_bound : ∀ z, ν.mean (fun i => G.payoff (d i) z) ≤ V + ε

namespace Saddle

variable (s : Saddle G I E ε)

def excess : ℝ :=
  s.ν.mean fun i => max ((G.A.rank (s.d i).word : ℝ) - Fintype.card R) 0

def effort : ℝ :=
  s.ν.mean fun i => G.price (s.d i).word.length + (G.price (s.d i).word.length) ^ 2

def loss : ℝ :=
  s.ν.mean fun i => (G.rows s.σ).totalLoss G.grid (G.eval (s.d i).word)

lemma excess_nonneg : 0 ≤ s.excess := s.ν.mean_nonneg fun _ => le_max_right _ _

lemma effort_nonneg : 0 ≤ s.effort := s.ν.mean_nonneg fun _ =>
  add_nonneg (s.benchmark.price _) (sq_nonneg _)

lemma loss_nonneg : 0 ≤ s.loss :=
  s.ν.mean_nonneg fun _ => sum_nonneg fun _ _ =>
    ((G.rows s.σ).C_nonneg _).trans ((G.rows s.σ).testLoss_lower _ _)

/-- B.2.46. Averaged empty-history comparison with explicit ε slack. -/
theorem identity [Nonempty R] :
    4 * Fintype.card R + 2 * s.excess + 4 * s.effort - 5 ≤ s.V + ε := by
  have h := (s.ν.mean_mono fun i => G.identity_lower s.benchmark (s.d i)).trans
    (s.max_bound _)
  rw [FiniteLaw.mean_sub, FiniteLaw.mean_add, FiniteLaw.mean_add, FiniteLaw.mean_const,
    FiniteLaw.mul_mean, FiniteLaw.mul_mean, FiniteLaw.mean_const] at h
  exact h

theorem terminal_bound [Nonempty R] : 2 * s.excess + 4 * s.effort ≤ 18 * E ^ 2 := by
  have hs : 1 ≤ E ^ 2 := one_le_pow₀ s.one_le
  linarith [s.identity, s.tol_le, s.high]

theorem effort_bound [Nonempty R] : s.effort ≤ 5 * E ^ 2 := by
  linarith [s.terminal_bound, s.excess_nonneg, sq_nonneg E]

lemma terminal_mean :
    s.ν.mean (fun i => G.terminal (s.d i).word) ≤
      4 * Fintype.card R + 4 * s.excess + 12 * s.effort := by
  have h (i : I) : G.terminal (s.d i).word ≤
      4 * Fintype.card R + 4 * max ((G.A.rank (s.d i).word : ℝ) - Fintype.card R) 0 +
        12 * (G.price (s.d i).word.length + (G.price (s.d i).word.length) ^ 2) := by
    unfold TerminalGame.terminal terminalCost
    linarith [le_max_left ((G.A.rank (s.d i).word : ℝ) - Fintype.card R) 0]
  have hm := s.ν.mean_mono h
  rw [FiniteLaw.mean_add, FiniteLaw.mean_add, FiniteLaw.mean_const,
    FiniteLaw.mul_mean, FiniteLaw.mul_mean] at hm
  exact hm

/-- B.2.47. The bound applies to the optimized loss. -/
theorem optimized_total [Nonempty R] : s.σ.mean G.penalty + s.loss ≤ 60 * E ^ 2 := by
  have h := s.ν.le_mean fun i => TerminalGame.optimized_ge s.min_bound (s.d i).word
  unfold TerminalGame.optimized at h
  rw [FiniteLaw.mean_sub, FiniteLaw.mean_sub, FiniteLaw.mean_const] at h
  change s.V - ε ≤ s.ν.mean (fun i => G.terminal (s.d i).word) -
    s.σ.mean G.penalty - s.loss at h
  have hsq : 1 ≤ E ^ 2 := one_le_pow₀ s.one_le
  linarith [s.low, s.terminal_mean, s.tol_le, s.terminal_bound, s.excess_nonneg]

theorem penalty_bound [Nonempty R] : s.σ.mean G.penalty ≤ 60 * E ^ 2 := by
  linarith [s.optimized_total, s.loss_nonneg]

theorem loss_bound [Nonempty R] : s.loss ≤ 60 * E ^ 2 := by
  have h : 0 ≤ s.σ.mean G.penalty := s.σ.mean_nonneg fun _ => (historyCost_pos _ _ _).le
  linarith [s.optimized_total]

theorem unshifted_total [Nonempty R] :
    s.ν.mean (fun i => G.shiftedGap s.σ [] (s.d i)) ≤ 2 * ε := by
  have h := TerminalGame.shifted_gap_mean s.ν s.d s.benchmark.historyScale
    s.min_bound s.max_bound []
  have he : G.shiftedPenalty [] = G.penalty := by
    funext z
    simp [TerminalGame.shiftedPenalty, TerminalGame.penalty]
  simpa [he] using h

variable [Nonempty R]

/-- B.2.48. A change of the maximizing history law is charged once,
even though it is common to every tested output. -/
theorem penalty_shift (g : List ι)
    (hsmall : 50 * log (Fintype.card Q + 1 : ℝ) * (g.length / G.B) ≤ 1 / 2) :
    s.σ.mean (G.shiftedPenalty g) - s.σ.mean G.penalty ≤
      6000 * (log (Fintype.card Q + 1 : ℝ) * (g.length / G.B)) * E ^ 2 := by
  have h := s.σ.mean_mono fun z : Transform G.A =>
    historyCost_shift (Fintype.card Q) (l := z.cost) s.benchmark.historyScale
      (Nat.cast_nonneg g.length) hsmall
  rw [FiniteLaw.mean_sub, FiniteLaw.mul_mean] at h
  have hlog : 0 ≤ log (Fintype.card Q + 1 : ℝ) := log_nonneg (by simp)
  have hB := s.benchmark.historyScale
  apply h.trans
  have ht := mul_le_mul_of_nonneg_left s.penalty_bound
    (show 0 ≤ 100 * log (Fintype.card Q + 1 : ℝ) * (g.length / G.B) by positivity)
  unfold TerminalGame.penalty at ht
  linarith

theorem effort_shift (g : List ι) {u : ℝ} (hu : 0 ≤ u) (hg : G.ShiftAffordable g.length u) :
    s.ν.mean (fun i =>
      terminalCost (G.price (g.length + (s.d i).word.length)) -
      terminalCost (G.price (s.d i).word.length)) ≤ 144 * u * E ^ 2 := by
  have h := s.ν.mean_mono fun i => hg (s.d i).word.length
  rw [FiniteLaw.mul_mean, FiniteLaw.mean_add, FiniteLaw.mean_const] at h
  have hsq : 1 ≤ E ^ 2 := one_le_pow₀ s.one_le
  have h₂ : 1 + s.effort ≤ 6 * E ^ 2 := by linarith [s.effort_bound]
  apply h.trans
  change 24 * u * (1 + s.effort) ≤ _
  linarith [mul_le_mul_of_nonneg_left h₂ hu]

/-- B.2.49. This estimate is uniform over all g fitting the two budgets.
No supremum over translations is taken inside the expectation. -/
theorem shift_bound (g : List ι) {u : ℝ} (hu : 50 * u ≤ 1 / 2)
    (hB : log (Fintype.card Q + 1 : ℝ) * (g.length / G.B) ≤ u)
    (hg : G.ShiftAffordable g.length u) :
    s.ν.mean (fun i => G.shiftedGap s.σ g (s.d i)) ≤ 2 * ε + 6144 * u * E ^ 2 := by
  have h := TerminalGame.shifted_gap_mean s.ν s.d s.benchmark.historyScale
    s.min_bound s.max_bound g
  have h₁ := s.penalty_shift g (by linarith)
  have hlog : 0 ≤ log (Fintype.card Q + 1 : ℝ) := log_nonneg (by simp)
  have hu₀ : 0 ≤ u := (mul_nonneg hlog (div_nonneg (Nat.cast_nonneg _) s.benchmark.historyScale.le)).trans hB
  have h₂ := s.effort_shift g hu₀ hg
  linarith [mul_le_mul_of_nonneg_right hB (sq_nonneg E)]

end Saddle

end Cerny.Phase
