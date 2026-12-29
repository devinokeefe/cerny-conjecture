module

public import Cerny.PhaseGame

/-!
# B.2. Linear and localized terminal prices

For the global problem the charge is linear. To use only rank comparisons
through a bounded horizon add an exponential barrier of height at least n
beyond K+D, while the cost increase at short shifts remains controlled.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Real

/-- A sharp enough shift bound for the local and global games. -/
theorem relative_terminal_shift {h h' u : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hstep : h' ≤ h + u / 3 * (1 + h)) :
    terminalCost h' - terminalCost h ≤ 24 * u * (1 + (h + h ^ 2)) := by
  let δ := u / 3 * (1 + h)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hupper : δ ≤ 1 + h := by
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  calc
    _ ≤ terminalCost (h + δ) - terminalCost h :=
      sub_le_sub (terminalCost_mono hh' hstep) le_rfl
    _ = 12 * δ * (1 + 2 * h + δ) := by unfold terminalCost; ring
    _ ≤ 12 * δ * (1 + 2 * h + (1 + h)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hupper) (by positivity)
    _ ≤ _ := by
      unfold δ
      have hpoly : 4 * (1 + h) * (1 + 2 * h + (1 + h)) ≤ 24 * (1 + (h + h ^ 2)) :=
        by nlinarith [sq_nonneg h]
      linarith [mul_le_mul_of_nonneg_left hpoly hu]

def localPrice (p c K D : ℝ) (l : ℕ) : ℝ := p * l + exp (c * ((l - K) / D))

variable {p c K D u : ℝ}

lemma localPrice_floor (l : ℕ) : p * l ≤ localPrice p c K D l :=
  le_add_of_nonneg_right (exp_pos _).le

lemma localPrice_nonneg (hp : 0 ≤ p) (l : ℕ) : 0 ≤ localPrice p c K D l :=
  (mul_nonneg hp (Nat.cast_nonneg _)).trans (localPrice_floor _)

/-- B.2.61. The comparison word pays at most one unit extra below K. -/
theorem localPrice_short (hc : 0 ≤ c) (hD : 0 < D) {l : ℕ} (hl : (l : ℝ) ≤ K) :
    localPrice p c K D l ≤ p * l + 1 := by
  apply add_le_add le_rfl
  exact exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hc (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hl) hD.le))

/-- B.2.62. The barrier covers the full rank beyond K+D. -/
theorem localPrice_long {n l : ℕ} (hp : 0 ≤ p) (hc : log (n + 1 : ℝ) ≤ c)
    (hD : 0 < D) (hl : K + D ≤ (l : ℝ)) : (n : ℝ) ≤ localPrice p c K D l := by
  have hc₀ : 0 ≤ c := (log_nonneg (by simp : 1 ≤ (n + 1 : ℝ))).trans hc
  have hr : 1 ≤ (l - K) / D := (le_div_iff₀ hD).mpr (by linarith)
  have he := exp_le_exp.mpr (hc.trans (le_mul_of_one_le_right hc₀ hr))
  rw [exp_log (by positivity : 0 < (n + 1 : ℝ))] at he
  unfold localPrice
  linarith [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) l)]

theorem localPrice_step (hp : 0 ≤ p) (hc : 0 ≤ c) (hD : 0 < D)
    (hu : 0 ≤ u) (hu' : u ≤ 1) {y : ℕ}
    (hy : p * y ≤ u / 3) (hg : 2 * (c * (y / D)) ≤ u / 3) (l : ℕ) :
    localPrice p c K D (y+l) ≤ localPrice p c K D l +
      u / 3 * (1 + localPrice p c K D l) := by
  have hstep := exp_short_increment
    (show 0 ≤ c * (y / D) by positivity) (by linarith)
  have h₁ : exp (c * (y / D)) ≤ 1 + u / 3 := by linarith
  have h₂ : exp (c * (((y+l : ℕ) - K) / D)) =
      exp (c * (y / D)) * exp (c * ((l - K) / D)) := by
    rw [← exp_add, Nat.cast_add]
    congr 1
    ring
  unfold localPrice
  rw [h₂, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_right h₁ (exp_pos (c * ((l - K) / D))).le,
    mul_nonneg hu (mul_nonneg hp (Nat.cast_nonneg (α := ℝ) l))]

namespace TerminalGame

variable {ι Ω R Q T : Type*} [Fintype Ω] [Fintype T]
    (G : TerminalGame ι Ω R Q T)

/-- B.2.63. The linear global price satisfies the shift contract. -/
theorem affordable_linear (hprice : ∀ l, G.price l = p * l) (hp : 0 ≤ p)
    (hu' : u ≤ 1) {y : ℕ} (hy : p * y ≤ u) : G.ShiftAffordable y u := by
  intro l
  rw [hprice, hprice, Nat.cast_add, mul_add, add_comm (p * y)]
  have hh := mul_nonneg hp (Nat.cast_nonneg (α := ℝ) l)
  have h₀ := mul_nonneg hp (Nat.cast_nonneg (α := ℝ) y)
  apply (terminalCost_shift h₀ (hy.trans hu')).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num))
    (add_le_add le_rfl (le_add_of_nonneg_right (sq_nonneg _)))
    (by positivity) (mul_nonneg (by norm_num) (h₀.trans hy))

/-- B.2.64. The local price satisfies the same shift contract with the
two stated shift budgets. -/
theorem affordable_local (hprice : G.price = localPrice p c K D)
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hD : 0 < D) (hu : 0 ≤ u) (hu' : u ≤ 1)
    {y : ℕ} (hy : p * y ≤ u / 3) (hg : 2 * (c * (y / D)) ≤ u / 3) :
    G.ShiftAffordable y u := by
  intro l
  rw [hprice]
  exact relative_terminal_shift (localPrice_nonneg hp _) (localPrice_nonneg hp _) hu hu'
    (localPrice_step hp hc hD hu hu' hy hg l)

end TerminalGame

end Cerny.Phase
