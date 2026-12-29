module

public import Cerny.PhaseCells

/-!
# B.2. Simultaneous auxiliary choices for a terminal map

Each output and each scale has its own vector and tangent. The optimized
loss can be approached arbitrarily closely at every fixed row law.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset

/-- A pure choice of all terminal auxiliaries. -/
structure Auxiliary (Q Y T : Type*) where
  a : Y → T → Q → ℝ
  u : Y → T → ℝ
  nonneg : ∀ y i, 0 ≤ u y i
  le_one : ∀ y i, u y i ≤ 1

def Auxiliary.zero (Q Y T : Type*) : Auxiliary Q Y T :=
  ⟨fun _ _ => (0 : Q → ℝ), fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => zero_le_one⟩

namespace Rows

variable {Ω R Q Y T : Type*} [Fintype Ω] [Fintype R] [Fintype T]
    (M : Rows Ω R Q) (D : Grid T) (f : Q → Y) (d : Auxiliary Q Y T)

def trialCell (y : Y) : ℝ :=
  M.C (cell R f y) (cell R f y) +
    D.law.mean fun i => M.extra (D.t i) (D.δ i) (cell R f y) (d.a y i) (d.u y i)

def trialGap (y : Y) (i : T) : ℝ :=
  M.gap (D.t i) (D.δ i) (cell R f y) (d.a y i) (d.u y i)

lemma trialGap_nonneg (y : Y) (i : T) : 0 ≤ M.trialGap D f d y i :=
  M.gap_nonneg (D.t_nonneg i) (D.δ_pos i).le (d.nonneg y i) (d.le_one y i)

lemma trialGap_valid (y : Y) (i : T) :
    M.Gap (D.t i) (D.δ i) (cell R f y) (d.a y i) (d.u y i)
      (M.trialGap D f d y i) :=
  M.gap_valid (D.t_nonneg i) (D.δ_pos i).le

lemma trialCell_zero (y : Y) :
    M.trialCell D f (.zero Q Y T) y = M.C (cell R f y) (cell R f y) := by
  simp [trialCell, Auxiliary.zero, extra_zero]

lemma cellGap (y : Y) :
    M.testLoss D (cell R f y) - M.trialCell D f d y =
      D.law.mean (M.trialGap D f d y) := by
  unfold testLoss trialCell trialGap gap
  rw [add_sub_add_left_eq_sub, FiniteLaw.mean_sub]

variable [Fintype Q] [DecidableEq Y]

def trialLoss : ℝ := ∑ y ∈ univ.image f, M.trialCell D f d y

/-- B.2.31. The loss difference is exactly the sum of the nonnegative
individual gaps. -/
theorem total_gap :
    M.totalLoss D f - M.trialLoss D f d =
      ∑ y ∈ univ.image f, D.law.mean (M.trialGap D f d y) := by
  unfold totalLoss trialLoss
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => M.cellGap D f d y

lemma trialLoss_le : M.trialLoss D f d ≤ M.totalLoss D f := by
  rw [← sub_nonneg, total_gap]
  exact sum_nonneg fun y _ => D.law.mean_nonneg (M.trialGap_nonneg D f d y)

lemma trialLoss_zero_nonneg : 0 ≤ M.trialLoss D f (.zero Q Y T) := by
  unfold trialLoss
  simp_rw [trialCell_zero]
  exact sum_nonneg fun _ _ => M.C_nonneg _

/-- B.2.32. For given tolerance ε choose a single full auxiliary action.
There are finitely many relevant outputs, even when Y itself is infinite. -/
theorem trialLoss_near {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Auxiliary Q Y T, M.totalLoss D f - M.trialLoss D f d < ε := by
  classical
  let k : ℝ := (univ.image f).card
  have hk : 0 ≤ k := Nat.cast_nonneg _
  let e := ε / (k + 1)
  have he : 0 < e := div_pos hε (by positivity)
  have hnear (y : Y) (i : T) :=
    M.exists_near_optimum (D.t i) (D.δ i) (cell R f y) he
  choose a u hu hu' h using hnear
  let d : Auxiliary Q Y T := ⟨a, u, hu, hu'⟩
  refine ⟨d, ?_⟩
  rw [total_gap]
  calc
    _ ≤ ∑ _ ∈ univ.image f, e :=
      sum_le_sum fun y _ => D.law.mean_le fun i => (h y i).le
    _ = k * e := by rw [sum_const, nsmul_eq_mul]
    _ < (k + 1) * e := mul_lt_mul_of_pos_right (by linarith) he
    _ = ε := by unfold e; field_simp

/-- B.2.33. A lower bound on the maximizing player's payoff against all
minimizing pure choices is preserved when we reoptimize the losses. -/
theorem optimized_lower {v c : ℝ} (h : ∀ d, v ≤ c - M.trialLoss D f d) :
    v ≤ c - M.totalLoss D f := by
  by_contra! hlt
  obtain ⟨d, hd⟩ := M.trialLoss_near D f (sub_pos.mpr hlt)
  linarith [h d]

end Rows

end Cerny.Phase
