module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Part 1.5. Growth on doubling budgets

For the nonlinear lower recurrence in the finite rank iteration, the
quadratic function G(w) = U w + 16 w² doubles at each step with positive w.
This avoids estimating a product of step-dependent factors. Since
G(w) ≤ 5UD/4 for 0 ≤ w ≤ D ≤ U/64, the endpoint estimate has the same
constant five as the finite iteration.
-/

@[expose] public section

namespace Cerny.RankGrowth

noncomputable def potential (U w : ℝ) : ℝ := U * w + 16 * w ^ 2

theorem potential_double {U w w' : ℝ} (hu : 0 < U)
    (hw : 0 < w) (hsmall : 64 * w ≤ U)
    (hstep : 2 * U * w - 16 * w ^ 2 ≤ U * w') :
    0 < w' ∧ 2 * potential U w ≤ potential U w' := by
  have hratio : 7 / 4 * w ≤ w' := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [hstep, mul_le_mul_of_nonneg_right hsmall hw.le]
  have hsq := pow_le_pow_left₀ (by positivity) hratio 2
  refine ⟨lt_of_lt_of_le (by positivity) hratio, ?_⟩
  unfold potential
  linarith only [hsq, hstep, sq_nonneg w]

theorem potential_le {U w D : ℝ} (hu : 0 < U) (hw : 0 < w)
    (hbound : w ≤ D) (hsmall : 64 * D ≤ U) :
    potential U w ≤ 5 / 4 * U * D := by
  have hratio : 64 * w ≤ U :=
    (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans hsmall
  unfold potential
  linarith only [mul_le_mul_of_nonneg_left hbound hu.le, mul_le_mul_of_nonneg_right hratio hw.le]

/-- Backward induction from the first budget whose double lies past H. -/
theorem potential_bound {U D : ℝ} {L H : ℕ}
    (hu : 0 < U) (hD : 0 ≤ D) (hsmall : 64 * D ≤ U)
    (W : ℕ → ℝ)
    (hbound : ∀ h : ℕ, L ≤ h → h ≤ H → W h ≤ D)
    (hstep : ∀ h : ℕ, L ≤ h → 2 * h + L ≤ H → 0 < W h →
      2 * U * W h - 16 * W h ^ 2 ≤ U * W (2 * h + L))
    (h : ℕ) (hl : L ≤ h) (hh : h ≤ H) (hw : 0 < W h) :
    (H : ℝ) * potential U (W h) ≤ 5 / 2 * U * D * ((h : ℝ) + L) := by
  by_cases hnext : 2 * h + L ≤ H
  · have hs := hbound h hl hh
    have hs' := (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 64)).trans hsmall
    obtain ⟨hw', hd⟩ := potential_double hu hw hs' (hstep h hl hnext hw)
    have hlt : h < 2 * h + L := by
      by_contra! hle
      have he : 2 * h + L = h := by omega
      rw [he] at hd
      have hp : 0 < potential U (W h) := by unfold potential; positivity
      linarith only [hd, hp]
    have hi := potential_bound hu hD hsmall W hbound hstep (2 * h + L)
      (by omega) hnext hw'
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hi
    linarith only [hi, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg H)]
  have hp := potential_le hu hw (hbound h hl hh) hsmall
  have hh' : (H : ℝ) ≤ 2 * ((h : ℝ) + L) := by
    exact_mod_cast (show H ≤ 2 * (h + L) by omega)
  have hn : 0 ≤ 5 / 4 * U * D := by positivity
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg H),
    mul_le_mul_of_nonneg_right hh' hn]
termination_by H - h
decreasing_by omega

theorem budget_bound {U D : ℝ} {L H : ℕ}
    (hu : 0 < U) (hD : 0 ≤ D) (hsmall : 64 * D ≤ U) (hH : 0 < H)
    (W : ℕ → ℝ)
    (hbound : ∀ h : ℕ, L ≤ h → h ≤ H → W h ≤ D)
    (hstep : ∀ h : ℕ, L ≤ h → 2 * h + L ≤ H → 0 < W h →
      2 * U * W h - 16 * W h ^ 2 ≤ U * W (2 * h + L))
    (h : ℕ) (hl : L ≤ h) (hh : h ≤ H) :
    W h ≤ 5 * D * h / H := by
  have hh' : 0 < (H : ℝ) := by exact_mod_cast hH
  by_cases hw : 0 < W h
  · have hp := potential_bound hu hD hsmall W hbound hstep h hl hh hw
    have hl' : (L : ℝ) ≤ h := by exact_mod_cast hl
    rw [le_div_iff₀ hh']
    apply le_of_mul_le_mul_left _ hu
    unfold potential at hp
    have hn : 0 ≤ U * D := mul_nonneg hu.le hD
    linarith only [hp, mul_le_mul_of_nonneg_left hl' hn,
      mul_nonneg hh'.le (sq_nonneg (W h))]
  exact (le_of_not_gt hw).trans (by positivity)

/-- Convert the unshifted recurrence into one with a quadratic error in
the shifted value alone. -/
theorem shift_recurrence {U d F F' : ℝ} (hu : 0 < U) (hd : 0 ≤ d)
    (hsmall : 64 * d ≤ U)
    (hstep : 2 * U * F - 2 * d ^ 2 - 8 * F ^ 2 ≤ U * F') :
    let B := 4 * d ^ 2 / U
    2 * U * (F - B) - 16 * (F - B) ^ 2 ≤ U * (F' - B) := by
  intro B
  have hb : U * B = 4 * d ^ 2 := mul_div_cancel₀ _ hu.ne'
  have hb0 : 0 ≤ B := by unfold B; positivity
  have hb1 : 32 * B ≤ U := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [hb, pow_le_pow_left₀ (by positivity) hsmall 2, sq_nonneg d]
  linarith only [hstep, hb, mul_le_mul_of_nonneg_right hb1 hb0, sq_nonneg (F - 2 * B)]

/-- The error term at the next scale absorbs the previous error via a
single quadratic inequality. -/
theorem absorb_square {U d e v : ℝ} (hu : 0 < U) (hd : 0 ≤ d)
    (hsmall : 64 * d ≤ U) (he : 0 ≤ e) (hinput : d ≤ U / 8 * v + 10 * e) :
    4 * d ^ 2 / U ≤ U / 8 * v ^ 2 + 5 * e := by
  rw [div_le_iff₀ hu]
  linarith only [mul_le_mul_of_nonneg_right hinput hd, mul_le_mul_of_nonneg_right hsmall he,
    sq_nonneg (d - U / 8 * v), sq_nonneg (U * v), mul_nonneg hu.le he]

end Cerny.RankGrowth
