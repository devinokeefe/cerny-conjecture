module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# B.2. Terminal game costs

The minimizing player pays a quadratic function of the terminal length.
The maximizing player pays the history penalty, which is subtracted in
the common payoff. Here the history penalty is exponential in scaled length.
It gives the same cutoff as the high power in Part 2 and a direct shift identity.
B in this file is the short history scale B₁.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Real

/-- Cost of a terminal word in units h = P times length divided by n². -/
def terminalCost (h : ℝ) : ℝ := 12 * (h + h ^ 2)

/-- Cost of a history of length l. The base is n+1 and the cutoff is 2B. -/
def historyCost (n : ℕ) (B l : ℝ) : ℝ := exp (50 * log (n + 1) * (l / B - 1))

lemma terminalCost_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ terminalCost h := by
  unfold terminalCost
  positivity

lemma terminalCost_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    terminalCost a ≤ terminalCost b := by
  unfold terminalCost
  gcongr

lemma historyCost_pos (n : ℕ) (B l : ℝ) : 0 < historyCost n B l := exp_pos _

lemma historyCost_mono (n : ℕ) {B l l' : ℝ} (hB : 0 < B) (hl : l ≤ l') :
    historyCost n B l ≤ historyCost n B l' := by
  apply exp_le_exp.mpr
  have hlog : 0 ≤ log (n + 1 : ℝ) := log_nonneg (by simp)
  gcongr

/-- B.2.1. All histories through B are affordable at cost at most one. -/
theorem historyCost_short (n : ℕ) {B l : ℝ} (hB : 0 < B) (hl : l ≤ B) :
    historyCost n B l ≤ 1 := by
  apply (historyCost_mono n hB hl).trans
  simp [historyCost, hB.ne']

/-- B.2.2. A polynomial upper bound on the cost cuts off all histories at 2B. -/
theorem historyCost_cutoff {n : ℕ} (hn : 0 < n) {B l : ℝ} (hB : 0 < B)
    (h : historyCost n B l ≤ (n + 1 : ℝ) ^ 40) : l < 2 * B := by
  have hN : 1 < (n : ℝ) + 1 := by simpa using (Nat.cast_pos (α := ℝ)).mpr hn
  have hlog := log_le_log (historyCost_pos _ _ _) h
  rw [historyCost, log_exp, log_pow, Nat.cast_ofNat] at hlog
  by_contra! hl
  have hl' : 2 ≤ l / B := (le_div_iff₀ hB).mpr hl
  nlinarith [mul_le_mul_of_nonneg_left hl' (log_pos hN).le, log_pos hN]

lemma exp_short_increment {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    exp x - 1 ≤ 2 * x := by
  have h := Real.add_one_le_exp (-x)
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos x)] at h
  have he : exp x ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_right hx' (exp_pos x).le]
  nlinarith [mul_le_mul_of_nonneg_left he hx]

/-- B.2.3. The maximizing history pays the increased concatenation cost.
This bound applies even when cheaper representatives exist. -/
theorem historyCost_shift (n : ℕ) {B l y : ℝ} (hB : 0 < B) (hy : 0 ≤ y)
    (hsmall : 50 * log (n + 1 : ℝ) * (y / B) ≤ 1 / 2) :
    historyCost n B (l + y) - historyCost n B l ≤
      (100 * log (n + 1 : ℝ) * (y / B)) * historyCost n B l := by
  let x := 50 * log (n + 1 : ℝ) * (y / B)
  have hlog : 0 ≤ log (n + 1 : ℝ) := log_nonneg (by simp)
  have hx : 0 ≤ x := by unfold x; positivity
  have hid : historyCost n B (l + y) = exp x * historyCost n B l := by
    unfold historyCost x
    rw [← exp_add]
    congr 1
    ring
  rw [hid, ← sub_one_mul]
  apply mul_le_mul_of_nonneg_right _ (historyCost_pos _ _ _).le
  apply (exp_short_increment hx hsmall).trans
  unfold x
  exact le_of_eq (by ring)

/-- B.2.4. The minimizing side pays the increase in terminal cost. -/
theorem terminalCost_shift {h δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    terminalCost (h + δ) - terminalCost h ≤ 24 * δ * (1 + h) := by
  unfold terminalCost
  nlinarith [mul_le_mul_of_nonneg_left hδ' hδ]

/-- B.2.5. Empty-history benchmark. k and r are rank counts, q is the sum of
the base squares, ℒ is the total loss, and a is the history penalty. -/
theorem benchmark_payoff {k r h a q ℒ : ℝ}
    (hh : 0 ≤ h) (hkr : r - k ≤ h) (ha : a ≤ 1)
    (hq : q ≤ k - r + (h + 1) + (h + 1) ^ 2) (hℒ : ℒ ≤ 2 * q) :
    4 * r + 2 * max (k - r) 0 + 4 * (h + h ^ 2) - 5 ≤
      4 * k + terminalCost h - a - ℒ := by
  unfold terminalCost
  rcases le_total 0 (k - r) with hc | hc
  · rw [max_eq_left hc]
    nlinarith [sq_nonneg h]
  · rw [max_eq_right hc]
    nlinarith [sq_nonneg h]

/-- B.2.6. The original terminal w gives the saddle upper bound. -/
theorem original_payoff {r h a ℒ : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) (hℒ : 0 ≤ ℒ) :
    4 * r + terminalCost h - a - ℒ ≤ 4 * r + 12 * (1 + h) ^ 2 := by
  unfold terminalCost
  linarith

/-- B.2.7. Averaged cost control at the saddle. The quantities e, s, a, q
are respectively mean positive rank excess, mean h+h², mean history penalty,
and mean sum of base squares. -/
theorem saddle_costs {r V E e s a q : ℝ}
    (hE : 1 ≤ E) (he : 0 ≤ e)
    (hlower : 4 * r + 2 * e + 4 * s - 5 ≤ V)
    (hupper : V ≤ 4 * r + 12 * E ^ 2)
    (hvalue : V ≤ 4 * r + 4 * e + 12 * s - a - q) :
    2 * e + 4 * s ≤ 17 * E ^ 2 ∧ a + q ≤ 56 * E ^ 2 := by
  have hsq : 1 ≤ E ^ 2 := one_le_pow₀ hE
  constructor <;> linarith

/-- B.2.8. In the translation comparison (k', Φ', L') corresponds to gu
against the original history. The affine and reoptimized losses use the
shifted history against u. Each empty inverse costs at most two, leaving
a favorable margin of two per lost rank. The costs may be averages. -/
theorem translated_game_gap {V k k' Φ Φ' a a' L' affine actual : ℝ}
    (horig : V ≤ 4 * k' + Φ' - a - L')
    (hshift : 4 * k + Φ - a' - affine ≤ V)
    (hpull : actual ≤ L' + 2 * (k - k')) :
    actual - affine + 2 * (k - k') ≤ (a' - a) + (Φ' - Φ) := by
  linarith

/-- B.2.9. Mean loss of optimality bound. Here u = log(n+1)·|g|/B₁.
The terminal price increment δ is at most u. -/
theorem translated_gap_bound {k k' Φ Φ' a a' affine actual u δ h E : ℝ}
    (hgap : actual - affine + 2 * (k - k') ≤ (a' - a) + (Φ' - Φ))
    (hk : k' ≤ k) (hE : 1 ≤ E) (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hδ' : δ ≤ u)
    (ha : a ≤ 56 * E ^ 2) (hh : h ≤ 5 * E ^ 2)
    (hshift : a' - a ≤ 100 * u * a)
    (hterm : Φ' - Φ ≤ 24 * δ * (1 + h)) :
    actual - affine ≤ 5744 * u * E ^ 2 := by
  have hsq : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have h1 : a' - a ≤ 100 * u * (56 * E ^ 2) :=
    hshift.trans (mul_le_mul_of_nonneg_left ha (by positivity))
  have h2 : Φ' - Φ ≤ 24 * u * (6 * E ^ 2) := by
    apply hterm.trans
    exact (mul_le_mul_of_nonneg_left (by linarith : 1 + h ≤ 6 * E ^ 2)
      (by positivity : 0 ≤ 24 * δ)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ' (by norm_num)) (by positivity))
  linarith

end Cerny.Phase
