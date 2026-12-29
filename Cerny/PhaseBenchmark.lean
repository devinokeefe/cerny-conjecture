module

public import Cerny.PhaseGame
public import Cerny.RecordsLaw

/-!
# B.2. Empty-history benchmark and finite saddle

Each missed output costs one unit. On the remaining cells the sum of
squares is bounded by the square of the total excess.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset

variable {R Y : Type*} [Fintype R] [DecidableEq Y]

def hits (f : R → Y) (y : Y) : ℝ := ∑ r, flag (f r = y)

lemma hits_sum (f : R → Y) :
    ∑ y ∈ univ.image f, hits f y = Fintype.card R := by
  unfold hits
  rw [sum_comm]
  have h (r : R) : ∑ y ∈ univ.image f, flag (f r = y) = 1 := by
    rw [sum_eq_single_of_mem (f r) (mem_image_of_mem f (mem_univ r))]
    · exact flag_of_true rfl
    · exact fun _ _ hne => flag_of_false hne.symm
  simp [h]

lemma hits_ge_one (f : R → Y) {y : Y} (hy : y ∈ univ.image f) :
    1 ≤ hits f y := by
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
  have h := single_le_sum (f := fun i => flag (f i = f r))
    (fun i _ => flag_nonneg _) hr
  rwa [flag_of_true rfl] at h

lemma hits_zero (f : R → Y) {y : Y} (hy : y ∉ univ.image f) :
    hits f y = 0 := by
  exact sum_eq_zero fun r hr =>
    flag_of_false (fun h => hy (mem_image.mpr ⟨r, hr, h⟩))

lemma hits_excess (f : R → Y) :
    ∑ y ∈ univ.image f, (hits f y - 1) ^ 2 ≤
      ((Fintype.card R : ℝ) - (univ.image f).card) ^ 2 := by
  let K := univ.image f
  have hs : ∑ y ∈ K, (hits f y - 1) = (Fintype.card R : ℝ) - K.card := by
    rw [sum_sub_distrib, hits_sum, sum_const, nsmul_eq_mul, mul_one]
  have hn (y : Y) (hy : y ∈ K) : 0 ≤ hits f y - 1 := sub_nonneg.mpr (hits_ge_one f hy)
  calc
    _ ≤ ∑ y ∈ K, (hits f y - 1) * ∑ z ∈ K, (hits f z - 1) := by
      apply sum_le_sum
      intro y hy
      rw [sq]
      exact mul_le_mul_of_nonneg_left (single_le_sum hn hy) (hn y hy)
    _ = _ := by rw [← sum_mul, hs, sq]

/-- B.2.41. Squared deviation from one for a row of counts. -/
theorem hits_squares (f : R → Y) (S : Finset Y) (hS : univ.image f ⊆ S)
    {h : ℝ} (hloss : (Fintype.card R : ℝ) - (univ.image f).card ≤ h) :
    ∑ y ∈ S, (hits f y - 1) ^ 2 ≤ (S.card : ℝ) - Fintype.card R + h + h ^ 2 := by
  have hp : 0 ≤ (Fintype.card R : ℝ) - (univ.image f).card := by
    apply sub_nonneg.mpr
    exact_mod_cast card_image_le.trans_eq card_univ
  have hm : ∑ y ∈ S \ univ.image f, (hits f y - 1) ^ 2 =
      (S.card : ℝ) - (univ.image f).card := by
    calc
      _ = ∑ _ ∈ S \ univ.image f, (1 : ℝ) := by
        apply sum_congr rfl
        intro y hy
        simp [hits_zero f (mem_sdiff.mp hy).2]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset hS,
          Nat.cast_sub (card_le_card hS)]
  rw [← sum_sdiff hS, hm]
  linarith [hits_excess f, pow_le_pow_left₀ hp hloss 2]

namespace Rows

variable {Ω Q : Type*} [Fintype Ω] [Fintype Q] [Nonempty R] (M : Rows Ω R Q)

/-- B.2.42. Averaging the row bound under the prior keeps the same loss.
The count may include repeated outputs under f. -/
theorem cell_squares (f : Q → Y) {h : ℝ}
    (hloss : ∀ ω, (Fintype.card R : ℝ) - (univ.image (f ∘ M.X ω)).card ≤ h) :
    ∑ y ∈ univ.image f, M.C (cell R f y) (cell R f y) ≤
      ((univ.image f).card : ℝ) - Fintype.card R + h + h ^ 2 := by
  simp_rw [C_self, row_cell]
  rw [← FiniteLaw.mean_sum]
  apply M.law.mean_le
  intro ω
  apply hits_squares (f ∘ M.X ω) _ _ (hloss ω)
  intro y hy
  obtain ⟨r, _, rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨_, mem_univ _, rfl⟩

lemma trialLoss_upper (f : Q → Y) {T : Type*} [Fintype T] (D : Grid T) (d : Auxiliary Q Y T)
    {h : ℝ} (hloss : ∀ ω, (Fintype.card R : ℝ) - (univ.image (f ∘ M.X ω)).card ≤ h) :
    M.trialLoss D f d ≤ 2 * (((univ.image f).card : ℝ) - Fintype.card R + h + h ^ 2) := by
  apply (M.trialLoss_le D f d).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (M.cell_squares f hloss)
    (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => M.testLoss_upper _ _

end Rows

namespace TerminalGame

variable {ι Ω Q T : Type*} [Fintype Ω] [Fintype T] [Fintype Q] [DecidableEq Q]
    (G : TerminalGame ι Ω R Q T)

/-- The prior may contain repeated histories. The two inequalities are the
rank comparison and its consequence for a history short enough to cost
at most one before the terminal is appended. -/
structure Benchmark : Prop where
  price : ∀ l, 0 ≤ G.price l
  historyScale : 0 < G.B
  rank : ∀ v, (Fintype.card R : ℝ) - G.A.rank v ≤ G.price v.length
  prior_loss : ∀ ω v,
    (Fintype.card R : ℝ) - (univ.image (G.eval v ∘ G.X ω)).card ≤ G.price v.length + 1

/-- B.2.43. Lower bound at the empty history, for every minimizing action. -/
theorem identity_lower [Nonempty R] (h : G.Benchmark) (d : Action ι Q T) :
    4 * Fintype.card R + 2 * max ((G.A.rank d.word : ℝ) - Fintype.card R) 0 +
      4 * (G.price d.word.length + (G.price d.word.length) ^ 2) - 5 ≤
      G.payoff d (transform G.A []) := by
  have hprice := h.price d.word.length
  have hpen : G.penalty (transform G.A []) ≤ 1 := by
    unfold penalty
    rw [transform_nil_cost, Nat.cast_zero]
    exact historyCost_short _ h.historyScale h.historyScale.le
  have hloss := (G.fixedRows (transform G.A [])).trialLoss_upper (G.eval d.word)
    G.grid d.aux (h := G.price d.word.length + 1) (fun ω => h.prior_loss ω d.word)
  exact benchmark_payoff hprice (h.rank d.word) hpen le_rfl hloss

theorem identity_base [Nonempty R] (h : G.Benchmark) (d : Action ι Q T) :
    4 * (Fintype.card R : ℝ) - 5 ≤ G.payoff d (transform G.A []) := by
  apply le_trans _ (G.identity_lower h d)
  have h₁ := le_max_right ((G.A.rank d.word : ℝ) - Fintype.card R) 0
  have h₂ := h.price d.word.length
  linarith [sq_nonneg (G.price d.word.length)]

/-- B.2.44. Upper bound at a comparison terminal of exactly r outputs,
under any history. -/
theorem terminal_upper (h : G.Benchmark) {w : List ι} (hw : G.A.rank w = Fintype.card R)
    (z : Transform G.A) :
    G.payoff ⟨w, .zero Q Q T⟩ z ≤
      4 * (Fintype.card R : ℝ) + 12 * (1 + G.price w.length) ^ 2 := by
  have hh := h.price w.length
  have ha : 0 ≤ G.penalty z := (historyCost_pos _ _ _).le
  change 4 * (G.A.rank w : ℝ) + terminalCost (G.price w.length) - G.penalty z -
    (G.fixedRows z).trialLoss G.grid (G.eval w) (.zero Q Q T) ≤ _
  rw [hw]
  exact original_payoff hh ha ((G.fixedRows z).trialLoss_zero_nonneg G.grid _)

/-- B.2.45. The saddle inequalities and the value window follow for any
positive tolerance without any bound on the auxiliary vectors. -/
theorem saddle [Nonempty R] (h : G.Benchmark) {w : List ι}
    (hw : G.A.rank w = Fintype.card R) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℝ, 4 * (Fintype.card R : ℝ) - 5 ≤ V ∧
      V ≤ 4 * (Fintype.card R : ℝ) + 12 * (1 + G.price w.length) ^ 2 ∧
      ∃ (σ : FiniteLaw (Transform G.A)) (s : Finset (Action ι Q T)) (ν : FiniteLaw s),
        (∀ i, V - ε ≤ σ.mean (G.payoff i)) ∧
        (∀ z, ν.mean (fun i => G.payoff i.val z) ≤ V + ε) := by
  classical
  refine approximate_minimax G.payoff hε ⟨FiniteLaw.point (transform G.A []), ?_⟩
    ⟨⟨w, .zero Q Q T⟩, G.terminal_upper h hw⟩
  intro d
  rw [FiniteLaw.mean_point]
  exact G.identity_base h d

end TerminalGame

end Cerny.Phase
