module

public import Cerny.PhaseTranslate

/-!
# B.2. Selecting a single terminal word

For a fixed prior choose one minimizing action that controls its rank
and price together with every cell's worst translated square. The resulting
test is uniform over the translation menu for this fixed prior.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset Real

lemma recordBudget_pos {n m : ℕ} {E ε u : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u) :
    0 < recordBudget n m E ε u := by
  have hΛ : 0 ≤ translatedBudget m E ε u := by
    unfold translatedBudget gridSize
    positivity
  unfold recordBudget
  positivity

variable {I : Type*} [Fintype I]

lemma prob_finset (ν : FiniteLaw I) (S : Finset I) :
    ν.prob (fun i => i ∈ S) = ∑ i ∈ S, ν.wt i := by
  classical
  unfold FiniteLaw.prob FiniteLaw.mean
  have h : S = univ.filter (fun i => i ∈ S) := by ext i; simp
  conv_rhs => rw [h, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [hi, flag]

/-- B.2.57. Simultaneous selection over a subfamily of mass at least 1/2.
The first cost is aggregated on that subfamily only. -/
theorem select_two (ν : FiniteLaw I) (S : Finset I) (x y : I → ℝ) {D H : ℝ}
    (hD : 0 < D) (hH : 0 < H) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hm : 1 / 2 ≤ ν.prob (fun i => i ∈ S))
    (h₁ : ∑ i ∈ S, ν.wt i * x i ≤ D) (h₂ : ν.mean y ≤ 9 * H) :
    ∃ i ∈ S, x i ≤ 21 * D ∧ y i ≤ 21 * H := by
  have h₂' : ∑ i ∈ S, ν.wt i * y i ≤ 9 * H :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ =>
      mul_nonneg (ν.nonneg i) (hy i)).trans h₂
  rw [prob_finset] at hm
  by_contra! h
  have hb (i : I) (hi : i ∈ S) : 21 * D * H ≤ H * x i + D * y i := by
    by_cases hc : x i ≤ 21 * D
    · linarith [mul_lt_mul_of_pos_left (h i hi hc) hD, mul_nonneg hH.le (hx i)]
    · linarith [mul_lt_mul_of_pos_left (lt_of_not_ge hc) hH, mul_nonneg hD.le (hy i)]
  have hsum :
      (21 * D * H) * ∑ i ∈ S, ν.wt i ≤
        H * (∑ i ∈ S, ν.wt i * x i) + D * (∑ i ∈ S, ν.wt i * y i) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    linarith [mul_le_mul_of_nonneg_left (hb i hi) (ν.nonneg i)]
  linarith [mul_le_mul_of_nonneg_left h₁ hH.le, mul_le_mul_of_nonneg_left h₂' hD.le,
    mul_le_mul_of_nonneg_left hm (mul_pos hD hH).le, mul_pos hD hH]

namespace Saddle

variable {ι Ω R Q T Z : Type*} [Fintype Ω] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype R] [Nonempty R] {G : TerminalGame ι Ω R Q T} {E ε : ℝ}
    (s : Saddle G I E ε) {m : ℕ}

def selectedCost (i : I) : ℝ :=
  max ((G.A.rank (s.d i).word : ℝ) - Fintype.card R) 0 +
    (G.price (s.d i).word.length + (G.price (s.d i).word.length) ^ 2)

omit [Nonempty R] in
lemma selectedCost_nonneg (i : I) : 0 ≤ s.selectedCost i :=
  add_nonneg (le_max_right _ _) (add_nonneg (s.benchmark.price _) (sq_nonneg _))

lemma selectedCost_mean : s.ν.mean s.selectedCost ≤ 9 * E ^ 2 := by
  have he : s.ν.mean s.selectedCost = s.excess + s.effort := by
    unfold selectedCost
    rw [FiniteLaw.mean_add]
    rfl
  rw [he]
  linarith [s.terminal_bound, s.effort_nonneg]

/-- B.2.58. One terminal word and a deterministic envelope of squares.
The same envelope works for every translation. -/
theorem select_terminal [Fintype Z] [Nonempty Z]
    (menu : Menu G.grid (Fintype.card Q) m) (g : Z → List ι)
    (hr : Fintype.card R ≤ Fintype.card Q) {u : ℝ} (hu₀ : 0 ≤ u) (hu : 50 * u ≤ 1 / 2)
    (hB : ∀ z, log (Fintype.card Q + 1 : ℝ) * ((g z).length / G.B) ≤ u)
    (hg : ∀ z, G.ShiftAffordable (g z).length u)
    (hsmall : (Fintype.card Q : ℝ) * gridSize m * (2 * ε) ≤ 1 / 2) :
    ∃ (i : I) (q : Q → ℝ), s.selectedCost i ≤ 21 * E ^ 2 ∧
      (∀ y, 0 ≤ q y) ∧
      (∑ y ∈ s.outputs i, q y) ≤ 21 * recordBudget (Fintype.card Q) m E ε u ∧
      ∀ y z, (s.shifted (g z)).C (s.column i y) (s.column i y) ≤ q y := by
  let F (i : I) (y : Q) (z : Z) :=
    (s.shifted (g z)).C (s.column i y) (s.column i y)
  have he (i : I) (y : Q) : ∃ z, ∀ z', F i y z' ≤ F i y z := by
    obtain ⟨z, _, h⟩ := exists_max_image univ (F i y) univ_nonempty
    exact ⟨z, fun z' => h z' (mem_univ _)⟩
  choose pick hpick using he
  let q (i : I) (y : Q) := F i y (pick i y)
  let x (i : I) := ∑ y ∈ s.outputs i, q i y
  have hn (i : I) (y : Q) : 0 ≤ q i y := (s.shifted _).C_nonneg _
  have hx (i : I) : 0 ≤ x i := sum_nonneg fun y _ => hn i y
  have h₁ : ∑ i ∈ s.retained (gridSize m), s.ν.wt i * x i ≤
      recordBudget (Fintype.card Q) m E ε u := by
    unfold x
    rw [← s.weight_sum _ q]
    exact s.translated_bound menu g hr hu₀ hu hB hg (fun c => pick c.1.val c.2.val)
  have hE : 0 < E ^ 2 := lt_of_lt_of_le zero_lt_one (one_le_pow₀ s.one_le)
  obtain ⟨i, _, hi, hc⟩ := select_two s.ν _ x s.selectedCost
    (recordBudget_pos s.tol.le hu₀) hE hx s.selectedCost_nonneg
    (s.retained_mass (gridSize_pos m).le hsmall) h₁ s.selectedCost_mean
  exact ⟨i, q i, hc, hn i, hi, hpick i⟩

end Saddle

end Cerny.Phase
