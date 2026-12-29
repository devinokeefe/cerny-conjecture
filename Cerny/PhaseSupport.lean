module

public import Cerny.PhaseSaddle

/-!
# B.2. Retained columns and weights

An index consists of a minimizing action and a nonempty terminal fibre.
The action is kept only when its total unshifted loss gap is small.
Every retained fibre inherits the action's original probability, with
no renormalization.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Saddle

open Finset

variable {ι Ω R Q T I : Type*} [Fintype Ω] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype R] [Fintype I] {G : TerminalGame ι Ω R Q T} {E ε : ℝ}
    (s : Saddle G I E ε)

def outputs (i : I) : Finset Q := G.A.fullImage (s.d i).word

def column (i : I) (y : Q) : Q → ℝ := cell R (G.eval (s.d i).word) y

def base (i : I) (y : Q) : ℝ := (G.rows s.σ).C (s.column i y) (s.column i y)

def totalGap (g : List ι) (i : I) : ℝ := G.shiftedGap s.σ g (s.d i)

def cellGap (g : List ι) (i : I) (y : Q) (x : T) : ℝ :=
  ((G.rows s.σ).push (G.eval g)).trialGap G.grid (G.eval (s.d i).word) (s.d i).aux y x

lemma cellGap_nonneg (g : List ι) (i : I) (y : Q) (x : T) : 0 ≤ s.cellGap g i y x :=
  ((G.rows s.σ).push (G.eval g)).trialGap_nonneg _ _ _ _ _

lemma totalGap_eq (g : List ι) (i : I) :
    s.totalGap g i = ∑ y ∈ s.outputs i, G.grid.law.mean (s.cellGap g i y) :=
  ((G.rows s.σ).push (G.eval g)).total_gap _ _ _

lemma totalGap_nonneg (g : List ι) (i : I) : 0 ≤ s.totalGap g i := by
  rw [totalGap_eq]
  exact sum_nonneg fun y _ => G.grid.law.mean_nonneg (s.cellGap_nonneg g i y)

lemma cellGap_le {L : ℝ} (hL : 0 ≤ L) (hw : ∀ x, 1 ≤ L * G.grid.law.wt x)
    (g : List ι) (i : I) (y : Q) (x : T) :
    s.cellGap g i y x ≤ L * G.grid.law.mean (s.cellGap g i y) := by
  have h := single_le_sum (f := fun z => G.grid.law.wt z * s.cellGap g i y z)
    (fun z _ => mul_nonneg (G.grid.law.nonneg z) (s.cellGap_nonneg g i y z)) (mem_univ x)
  exact (le_mul_of_one_le_left (s.cellGap_nonneg g i y x)
    (hw x)).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left h hL))

/-- Columns over an arbitrary set of actions. -/
abbrev Columns (S : Finset I) := (i : S) × ↥(s.outputs i.val)

def weight {S : Finset I} (c : s.Columns S) : ℝ := s.ν.wt c.1.val

lemma weight_nonneg {S : Finset I} (c : s.Columns S) : 0 ≤ s.weight c :=
  s.ν.nonneg _

lemma weight_sum (S : Finset I) (F : I → Q → ℝ) :
    ∑ c : s.Columns S, s.weight c * F c.1.val c.2.val =
      ∑ i ∈ S, s.ν.wt i * ∑ y ∈ s.outputs i, F i y := by
  rw [Fintype.sum_sigma, ← sum_coe_sort S]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, ← sum_coe_sort (s.outputs i.val)]
  rfl

lemma weight_sum_le (S : Finset I) (F : I → Q → ℝ)
    (hF : ∀ i y, 0 ≤ F i y) :
    ∑ c : s.Columns S, s.weight c * F c.1.val c.2.val ≤
      s.ν.mean (fun i => ∑ y ∈ s.outputs i, F i y) := by
  rw [weight_sum]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ =>
    mul_nonneg (s.ν.nonneg i) (sum_nonneg fun y _ => hF i y)

lemma weight_card (S : Finset I) : ∑ c : s.Columns S, s.weight c ≤ Fintype.card Q := by
  have h := s.weight_sum_le S (fun _ _ => 1) (fun _ _ => zero_le_one)
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  exact h.trans (s.ν.mean_le fun i => by exact_mod_cast (s.outputs i).card_le_univ)

lemma base_nonneg (i : I) (y : Q) : 0 ≤ s.base i y := (G.rows s.σ).C_nonneg _

lemma base_sum [Nonempty R] (S : Finset I) :
    ∑ c : s.Columns S, s.weight c * s.base c.1.val c.2.val ≤ 60 * E ^ 2 := by
  apply (s.weight_sum_le S s.base s.base_nonneg).trans
  apply le_trans _ s.loss_bound
  apply s.ν.mean_mono
  intro i
  exact sum_le_sum fun _ _ => (G.rows s.σ).testLoss_lower _ _

/-- B.2.50. Any one scale per retained column can be tested. The factor L
is an upper bound for the reciprocal probability of a single scale. -/
theorem selected_gap (S : Finset I) {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ x, 1 ≤ L * G.grid.law.wt x) (g : List ι) (pick : s.Columns S → T) :
    ∑ c : s.Columns S, s.weight c * s.cellGap g c.1.val c.2.val (pick c) ≤
      L * s.ν.mean (s.totalGap g) := by
  let F (i : I) (y : Q) := G.grid.law.mean (s.cellGap g i y)
  have hf (i : I) (y : Q) : 0 ≤ F i y :=
    G.grid.law.mean_nonneg (s.cellGap_nonneg g i y)
  calc
    _ ≤ L * ∑ c : s.Columns S, s.weight c * F c.1.val c.2.val := by
      rw [mul_sum]
      apply sum_le_sum
      intro c _
      rw [mul_left_comm L]
      exact mul_le_mul_of_nonneg_left (s.cellGap_le hL hw g _ _ _) (s.weight_nonneg c)
    _ ≤ _ := by
      have he : s.totalGap g = fun i => ∑ y ∈ s.outputs i, F i y :=
        funext (s.totalGap_eq g)
      rw [he]
      exact mul_le_mul_of_nonneg_left (s.weight_sum_le S F hf) hL

/-- Retention is determined solely by the unshifted gap. -/
def retained (L : ℝ) : Finset I := univ.filter fun i =>
  L * s.totalGap [] i ≤ 1 / (Fintype.card Q : ℝ)

lemma retained_cell_gap {L : ℝ} (hL : 0 ≤ L) (hw : ∀ x, 1 ≤ L * G.grid.law.wt x)
    (c : s.Columns (s.retained L)) (x : T) :
    s.cellGap [] c.1.val c.2.val x ≤ 1 / (Fintype.card Q : ℝ) := by
  apply (s.cellGap_le hL hw [] c.1.val c.2.val x).trans
  have h := (mem_filter.mp c.1.property).2
  apply le_trans _ h
  rw [totalGap_eq]
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (fun y _ => G.grid.law.mean_nonneg (s.cellGap_nonneg [] c.1.val y))
      c.2.property) hL

/-- B.2.51. Under the tolerance condition at least half the original
probability remains. This step does not condition the minimizing law. -/
theorem retained_mass [Nonempty R] {L : ℝ} (hL : 0 ≤ L)
    (hsmall : (Fintype.card Q : ℝ) * L * (2 * ε) ≤ 1 / 2) :
    1 / 2 ≤ s.ν.prob (fun i => i ∈ s.retained L) := by
  let N : ℝ := Fintype.card Q
  have hN : 0 < N := Nat.cast_pos.mpr G.A.card_pos
  have h (i : I) : flag (¬ i ∈ s.retained L) ≤ N * L * s.totalGap [] i := by
    by_cases hi : i ∈ s.retained L
    · rw [flag_of_false (not_not.mpr hi)]
      exact mul_nonneg (mul_nonneg hN.le hL) (s.totalGap_nonneg _ _)
    · rw [flag_of_true hi]
      have hh : 1 / N < L * s.totalGap [] i :=
        lt_of_not_ge fun he => hi (mem_filter.mpr ⟨mem_univ _, he⟩)
      rw [div_lt_iff₀ hN] at hh
      linarith
  have hmean : s.ν.prob (fun i => ¬ i ∈ s.retained L) ≤
      N * L * s.ν.mean (s.totalGap []) := by
    rw [← FiniteLaw.mul_mean]
    exact s.ν.mean_mono h
  rw [FiniteLaw.prob_not] at hmean
  have he : s.ν.mean (s.totalGap []) ≤ 2 * ε := s.unshifted_total
  have h' := (hmean.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hN.le hL))).trans hsmall
  linarith

end Cerny.Phase.Saddle
