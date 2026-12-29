module

public import Cerny.CodeFrobenius
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Case B, §7.2. Low-dimensional approximation to all masks

The affine error is estimated on the initial row only. Iteration uses a
uniform bound on absolute row sums and the squared operator norm estimate
from the deflation lemma.
-/

@[expose] public section
noncomputable section

namespace Cerny.Code

open Module

variable {σ : Type*} [Fintype σ] {θ M H : ℝ}
    {D E : σ → σ → ℝ} {q b : σ → ℝ}

/-- Affine iteration on an arbitrary row. -/
def trajectory (q : σ → ℝ) (D : σ → σ → ℝ) (b : σ → ℝ) : ℕ → σ → ℝ
  | 0 => b
  | l + 1 => q + act D (trajectory q D b l)

/-- The l-step affine error bound from one-step bound M. -/
def accumulated (H M : ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => M + H * accumulated H M l

theorem massAbs_add_le (a b : σ → ℝ) : massAbs (a + b) ≤ massAbs a + massAbs b := by
  simp only [massAbs, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_add_le _ _

theorem massAbs_act_le (hD : ∀ y, massAbs (D y) ≤ H) (b : σ → ℝ) :
    massAbs (act D b) ≤ H * massAbs b := by
  simp only [massAbs, act_apply]
  calc
    _ ≤ ∑ x, ∑ y, |b y * D y x| :=
      Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      simp only [abs_mul, ← Finset.mul_sum]
      rw [mul_comm H]
      exact mul_le_mul_of_nonneg_left (hD y) (abs_nonneg _)

/-- B7.2.5. Only one evaluation of the affine error is needed. -/
theorem iterate_error (hH : 0 ≤ H) (hD : ∀ y, massAbs (D y) ≤ H)
    (hb : massAbs (q + act D b - b) ≤ M) (l : ℕ) :
    massAbs (trajectory q D b l - b) ≤ accumulated H M l := by
  induction l with
  | zero => simp [trajectory, accumulated, massAbs]
  | succ l ih =>
    have heq : trajectory q D b (l + 1) - b =
        (q + act D b - b) + act D (trajectory q D b l - b) := by
      rw [trajectory, map_sub]
      abel
    rw [heq, accumulated]
    exact (massAbs_add_le _ _).trans (add_le_add hb
      ((massAbs_act_le hD _).trans (mul_le_mul_of_nonneg_left ih hH)))

theorem massAbs_sq_le (b : σ → ℝ) :
    (massAbs b)^2 ≤ (Fintype.card σ : ℝ) * score b := by
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs, massAbs, score] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : σ => (1 : ℝ)) (fun y => |b y|)

/-- B7.2.6. Squared norm contraction iterates. -/
theorem iterate_small (hθ : 0 ≤ θ) (he : ∀ a, score (act E a) ≤ θ * score a)
    (b : σ → ℝ) (l : ℕ) :
    score (trajectory 0 E b l) ≤ θ^l * score b := by
  induction l with
  | zero => simp [trajectory]
  | succ l ih =>
    rw [trajectory, zero_add, pow_succ', mul_assoc]
    exact (he _).trans (mul_le_mul_of_nonneg_left ih hθ)

/-- B7.2.7. A common low-dimensional space contains the differences of
all affine and weak trajectories at a given iteration. -/
theorem iterate_subspace {W : Submodule ℝ (σ → ℝ)}
    (hw : ∀ a, act D a - act E a ∈ W) (q : σ → ℝ) (l : ℕ) :
    ∃ V : Submodule ℝ (σ → ℝ), finrank ℝ V ≤ l * (finrank ℝ W + 1) ∧
      ∀ b, trajectory q D b l - trajectory 0 E b l ∈ V := by
  induction l with
  | zero => exact ⟨⊥, by simp, fun b => by simp [trajectory]⟩
  | succ l ih =>
    obtain ⟨V, hV, hmem⟩ := ih
    refine ⟨V.map (act D) ⊔ (W ⊔ Submodule.span ℝ {q}), ?_, ?_⟩
    · rw [Nat.succ_mul]
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
      exact Nat.add_le_add ((Submodule.finrank_map_le _ _).trans hV)
        ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
          (Nat.add_le_add_left (span_singleton_dim q) _))
    · intro b
      let y := trajectory q D b l
      let z := trajectory 0 E b l
      have heq : trajectory q D b (l + 1) - trajectory 0 E b (l + 1) =
          act D (y - z) + (act D z - act E z + q) := by
        rw [trajectory, trajectory, map_sub]
        unfold y z
        abel
      rw [heq]
      exact Submodule.add_mem_sup ⟨_, hmem b, rfl⟩
        (Submodule.add_mem_sup (hw z) (Submodule.mem_span_singleton_self _))

/-- B7.2.8. The approximation is uniform over every row with bounded score
and the given initial affine error. No hypotheses are imposed on iterates. -/
theorem low_dim_approximation (q : σ → ℝ) (D : σ → σ → ℝ)
    {m l : ℕ} (hθ : 0 ≤ θ) (hD : energy D ≤ (m : ℝ) * θ)
    (hH : 0 ≤ H) (hrow : ∀ y, massAbs (D y) ≤ H)
    (hl : (Fintype.card σ : ℝ)^2 * θ^l ≤ 1) (M : ℝ) :
    ∃ (V : Submodule ℝ (σ → ℝ)) (T : (σ → ℝ) → σ → ℝ),
      finrank ℝ V ≤ l * (m + 1) ∧ (∀ b, T b ∈ V) ∧
      ∀ b, score b ≤ Fintype.card σ → massAbs (q + act D b - b) ≤ M →
        massAbs (T b - b) ≤ accumulated H M l + 1 := by
  obtain ⟨W, E, hw, hdiff, he⟩ := exists_truncation D θ hθ hD
  obtain ⟨V, hV, hmem⟩ := iterate_subspace hdiff q l
  refine ⟨V, _, hV.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw _)), hmem, ?_⟩
  intro b hb herr
  have hweak : massAbs (trajectory 0 E b l) ≤ 1 := by
    have hs : (massAbs (trajectory 0 E b l))^2 ≤ 1 := by
      refine (massAbs_sq_le _).trans ?_
      refine le_trans (mul_le_mul_of_nonneg_left ((iterate_small hθ he b l).trans
        (mul_le_mul_of_nonneg_left hb (pow_nonneg hθ _))) (Nat.cast_nonneg _)) ?_
      exact le_trans (le_of_eq (by ring)) hl
    nlinarith
  rw [sub_right_comm]
  exact (massAbs_sub_le _ _).trans (add_le_add (iterate_error hH hrow herr l) hweak)

end Cerny.Code
