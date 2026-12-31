module

public import Cerny.Effective.B.RowanBounds
public import Cerny.Effective.Interfaces

/-!
# Explicit form of `Cerny.Rowan.small_support`

`small_support_at` (modified copy) is applied with `t = ⌊2/ξ⌋ + 1` levels and the
tolerance `τ' = exp(-(8X)^8)`, `X = k/(βξ)`. A smaller `τ` makes the `Setting` stronger
and the conclusion weaker, so the result at `τ'` gives the result at every `τ ≤ τ'`.
The bounds `routeTau_ge`, `routeR_le` give `log(1/routeTau), log routeR = O(X²)`, and
`log n ≥ (256 X)^16` covers every size condition of `Envelope`.
-/

@[expose] public section

namespace Cerny.Effective.B

open Cerny Cerny.Rowan Cerny.Effective.Rowan

universe u

/-- `L ≤ n^ξ` from `log L ≤ ξ log n`, in exponential form. -/
theorem le_rpow_of_exp {n : ℕ} {ξ L y : ℝ} (hn : 0 < (n : ℝ)) (hy : y ≤ ξ * Real.log n)
    (hL : L ≤ Real.exp y) : L ≤ (n : ℝ) ^ ξ := by
  rw [Real.rpow_def_of_pos hn]
  exact hL.trans (Real.exp_le_exp.mpr (by linarith))

/-- The two inequalities of `Cerny.Rowan.threshold` at `τ' = exp(-M)`. -/
theorem threshold_bounds {k t : ℕ} {β X M : ℝ} (hk : 1 ≤ k) (hβ : 0 < β) (hX4 : 4 ≤ X)
    (hβX : 4 ≤ β * X) (hkX : 4 * k ≤ X) (ht3 : (t : ℝ) ≤ 3 * X)
    (hM3 : 10 ^ 7 * X ^ 3 ≤ M) (hE : routeE k t ≤ 44 * X ^ 2) :
    (96 * k + 14 : ℝ) * Real.exp (-M) ≤ β / 2 ∧
      (12 + 2 * ((t : ℝ) + 1)) * Real.exp (-M) ≤ routeTau k t * β / 2 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hX0 : 0 < X := by linarith
  have hX2 : 4 * X ≤ X ^ 2 := by nlinarith
  have hX3 : 4 * X ^ 2 ≤ X ^ 3 := by nlinarith
  have hM0 : 0 < M := by nlinarith
  set τ' := Real.exp (-M) with hτ'
  have hτ'0 : 0 < τ' := Real.exp_pos _
  have hτ'M : τ' * (1 + M) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp M] :
      1 + M ≤ Real.exp M) hτ'0.le
    rwa [hτ', ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hτ'M' : τ' * M ≤ 1 := by nlinarith
  constructor
  · have h1 : (96 * k + 14 : ℝ) ≤ 28 * X := by linarith
    have h3 : 28 * X * τ' * X ≤ 2 := by
      have : 28 * X * X ≤ M := by nlinarith
      nlinarith
    have h4 : 2 / X ≤ β / 2 := by rw [div_le_iff₀ hX0]; nlinarith
    have h5 : 28 * X * τ' ≤ 2 / X := by rw [le_div_iff₀ hX0]; linarith
    calc (96 * k + 14 : ℝ) * τ' ≤ 28 * X * τ' := mul_le_mul_of_nonneg_right h1 hτ'0.le
      _ ≤ β / 2 := h5.trans h4
  · have hR := routeTau_ge (t := t) hk
    have h1 : (12 + 2 * ((t : ℝ) + 1)) ≤ 10 * X := by linarith
    have hb : 1 / (3 * X ^ 2) ≤ β / (12 * k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 12 * (k : ℝ) ≤ 3 * X := by linarith
      nlinarith
    have hEexp : Real.exp (-routeE k t) / (3 * X ^ 2) ≤ routeTau k t * β / 2 := by
      calc Real.exp (-routeE k t) / (3 * X ^ 2) =
            Real.exp (-routeE k t) * (1 / (3 * X ^ 2)) := by ring
        _ ≤ Real.exp (-routeE k t) * (β / (12 * k)) :=
            mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
        _ = Real.exp (-routeE k t) / (6 * k) * β / 2 := by field_simp; ring
        _ ≤ routeTau k t * β / 2 := by gcongr
    have hgap : 30 * X ^ 3 ≤ Real.exp (M - routeE k t) := by
      have := Real.add_one_le_exp (M - routeE k t)
      nlinarith
    have e : Real.exp (M - routeE k t) * τ' = Real.exp (-routeE k t) := by
      rw [hτ', ← Real.exp_add]; ring_nf
    have h2 : 10 * X * τ' * (3 * X ^ 2) ≤ Real.exp (-routeE k t) := by
      have : 10 * X * τ' * (3 * X ^ 2) = (30 * X ^ 3) * τ' := by ring
      rw [this, ← e]
      exact mul_le_mul_of_nonneg_right hgap hτ'0.le
    have h3 : 10 * X * τ' ≤ Real.exp (-routeE k t) / (3 * X ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; exact h2
    calc (12 + 2 * ((t : ℝ) + 1)) * τ' ≤ 10 * X * τ' := mul_le_mul_of_nonneg_right h1 hτ'0.le
      _ ≤ _ := h3.trans hEexp

set_option maxHeartbeats 400000 in
/-- The envelope of `Cerny.Rowan.small_support` at `τ' = exp(-M)`, from `M ≤ ξ log n`. -/
theorem envelope_bounds {n k t : ℕ} {β ξ X M : ℝ} (hk : 1 ≤ k) (hβ : 0 < β) (hξ : 0 < ξ)
    (hξ4 : ξ ≤ 1 / 4) (ht2 : 2 < ξ * t) (hX4 : 4 ≤ X) (hξX : 1 ≤ ξ * X) (hkX : 4 * k ≤ X)
    (hkb : (k : ℝ) / β ≤ X / 4) (hβ4 : 1 / (β / 4) ≤ X) (ht3 : (t : ℝ) ≤ 3 * X)
    (hM3 : 10 ^ 7 * X ^ 3 ≤ M) (hE : routeE k t ≤ 44 * X ^ 2) (hn0 : 0 < (n : ℝ))
    (hMΛ : M ≤ ξ * Real.log n) (hΛ2 : 65536 * X ^ 2 ≤ Real.log n) :
    Envelope n k t β ξ (Real.exp (-M)) (routeR k t) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hX0 : 0 < X := by linarith
  have hX2 : 4 * X ≤ X ^ 2 := by nlinarith
  have hX3 : 4 * X ^ 2 ≤ X ^ 3 := by nlinarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  set Λ := Real.log n with hΛ
  have hn : Real.exp Λ = n := by rw [hΛ, Real.exp_log hn0]
  have hΛ0 : 0 < Λ := by nlinarith
  have hexpM : M + 1 ≤ Real.exp M := Real.add_one_le_exp M
  have hMle : ∀ L : ℝ, L ≤ M → L ≤ (n : ℝ) ^ ξ := fun L hL =>
    le_rpow_of_exp hn0 hMΛ (by linarith)
  refine envelope_at hβ hξ4 ht2 (hMle _ (by nlinarith)) (hMle _ ?_) (hMle _ ?_) ?_ ?_ ?_ ?_
    (hMle _ ?_) ?_ ?_ ?_
  · -- 16384 (32k+2)/(β/4) + 16 ≤ M
    have e : 16384 * ((32 * k : ℝ) + 2) / (β / 4) = 65536 * (32 * k + 2) / β := by
      field_simp; norm_num
    rw [e]
    have h1 : 65536 * (32 * (k : ℝ) + 2) / β ≤ 65536 * 34 * (k / β) := by
      rw [div_le_iff₀ hβ, mul_assoc (65536 * 34 : ℝ), div_mul_cancel₀ _ hβ.ne']
      nlinarith
    nlinarith
  · have : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    nlinarith
  · -- log n / n^ξ < 1/2
    rw [Real.rpow_def_of_pos hn0, ← hΛ, div_lt_iff₀ (Real.exp_pos _)]
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Λ * ξ by positivity)
    have h2 : 1 ≤ ξ ^ 2 * X ^ 2 := by nlinarith
    have hΛξ : 4 < ξ ^ 2 * Λ := by nlinarith
    have : 2 * Λ < (Λ * ξ) ^ 2 / 2 := by nlinarith
    nlinarith
  · -- 1/(β/4) < n
    have h3 : Λ < n := by have := Real.add_one_le_exp Λ; rw [hn] at this; linarith
    nlinarith
  · -- 1 < n
    have := Real.add_one_le_exp Λ
    rw [hn] at this
    linarith
  · -- multiplier t ^ t ≤ n
    unfold multiplier
    have h1 : 2 * ((t : ℝ) + 7) ≤ Real.exp (2 * (t + 7)) := by
      linarith [Real.add_one_le_exp (2 * ((t : ℝ) + 7))]
    have h2 : (t : ℝ) * (2 * (t + 7)) ≤ Λ := by
      have : (t : ℝ) * (2 * (t + 7)) ≤ 3 * X * (2 * (3 * X + 7)) :=
        mul_le_mul ht3 (by linarith) (by positivity) (by positivity)
      nlinarith
    calc (2 * ((t : ℝ) + 7)) ^ t ≤ Real.exp (2 * (t + 7)) ^ t :=
          pow_le_pow_left₀ (by positivity) h1 t
      _ = Real.exp (t * (2 * (t + 7))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp Λ := Real.exp_le_exp.mpr h2
      _ = n := hn
  · -- (k+2)(t+1) ≤ M
    have h3 : ((k : ℝ) + 2) * (t + 1) ≤ X * (4 * X) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    nlinarith
  · -- k+2 ≤ n^(ξ/2)
    rw [Real.rpow_def_of_pos hn0]
    have h1 : (k : ℝ) + 2 ≤ M / 2 + 1 := by linarith
    have h2 : M / 2 + 1 ≤ Real.exp (M / 2) := Real.add_one_le_exp _
    exact (h1.trans h2).trans (Real.exp_le_exp.mpr (by rw [← hΛ]; linarith))
  · -- 1/τ' ≤ n^ξ
    rw [one_div, ← Real.exp_neg, neg_neg]
    exact le_rpow_of_exp hn0 hMΛ le_rfl
  · -- routeR ≤ n^ξ
    refine le_rpow_of_exp hn0 hMΛ ((routeR_le (t := t) hk).trans ?_)
    have h1 : 44800 * (k : ℝ) ^ 2 ≤ Real.exp (44800 * (k : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp (44800 * (k : ℝ) ^ 2)]
    have h2 : 44800 * (k : ℝ) ^ 2 + 2 * routeE k t ≤ M := by
      have h4 : (4 * (k : ℝ)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hkX 2
      have : 16 * (k : ℝ) ^ 2 ≤ X ^ 2 := by linarith
      linarith
    calc 44800 * (k : ℝ) ^ 2 * Real.exp (2 * routeE k t) ≤
          Real.exp (44800 * (k : ℝ) ^ 2) * Real.exp (2 * routeE k t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (44800 * (k : ℝ) ^ 2 + 2 * routeE k t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp M := Real.exp_le_exp.mpr h2

/-- `SmallSupportExplicit` with the constant `16`. -/
theorem small_support_16 : SmallSupportExplicit.{u} 16 := by
  intro k β ξ hk hβ hβ1 hξ hξ4 τ hτ hτle n hn ι _ A Y G B d Kt ρ p a w z
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβξ : 0 < β * ξ := mul_pos hβ hξ
  have hβξ4 : β * ξ ≤ 1 / 4 := by nlinarith
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = k / (β * ξ) := ⟨_, rfl⟩
  have hXk : X * (β * ξ) = k := by rw [hXdef]; field_simp
  have hX4 : 4 ≤ X := by nlinarith
  have hX0 : 0 < X := by linarith
  have hξX : 1 ≤ ξ * X := by nlinarith
  have hβX : 4 ≤ β * X := by nlinarith
  have hkX : 4 * k ≤ X := by nlinarith
  have hkb : (k : ℝ) / β ≤ X / 4 := by rw [div_le_iff₀ hβ]; nlinarith
  have hβ4 : 1 / (β / 4) ≤ X := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hbig : (256 * X) ^ 16 ≤ Real.log n := by
    have h := (Real.le_log_iff_exp_le hn0).mpr hn
    have e : ((16 : ℕ) : ℝ) / (β * ξ / ((16 : ℕ) * k)) = 256 * X := by
      rw [hXdef]; push_cast; field_simp; ring
    rwa [e] at h
  have h256 : 1 ≤ 256 * X := by linarith
  have hΛ2 : 65536 * X ^ 2 ≤ Real.log n := by
    have := pow_le_pow_right₀ h256 (show 2 ≤ 16 by norm_num)
    nlinarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (8 * X) ^ 8 := ⟨_, rfl⟩
  have hM3 : 10 ^ 7 * X ^ 3 ≤ M := by
    have h8 : X ^ 3 ≤ X ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [hMdef, mul_pow]
    nlinarith
  have hMΛ : M ≤ ξ * Real.log n := by
    have h1 : (8 * X) ^ 8 ≤ (8 * X) ^ 15 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (8 * X) ^ 15 ≤ (256 * X) ^ 15 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h3 : (256 * X) ^ 15 ≤ ξ * (256 * X) ^ 16 := by
      have hp := pow_pos (show (0:ℝ) < 256 * X by linarith) 15
      have : 1 ≤ ξ * (256 * X) := by nlinarith
      calc (256 * X) ^ 15 ≤ (ξ * (256 * X)) * (256 * X) ^ 15 := le_mul_of_one_le_left hp.le this
        _ = ξ * (256 * X) ^ 16 := by ring
    have h4 : ξ * (256 * X) ^ 16 ≤ ξ * Real.log n := mul_le_mul_of_nonneg_left hbig hξ.le
    rw [hMdef]; linarith
  -- the number of levels
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = ⌊2 / ξ⌋₊ + 1 := ⟨_, rfl⟩
  have ht2 : 2 < ξ * t := by
    have h := Nat.lt_floor_add_one (2 / ξ)
    rw [htdef]; push_cast
    rw [div_lt_iff₀ hξ] at h
    linarith
  have ht3 : (t : ℝ) ≤ 3 * X := by
    rw [htdef]; push_cast
    have h := Nat.floor_le (show 0 ≤ 2 / ξ by positivity)
    have : 2 / ξ ≤ 2 * X := by rw [div_le_iff₀ hξ]; linarith
    linarith
  have hE : routeE k t ≤ 44 * X ^ 2 := by
    unfold routeE
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 : (t : ℝ) + 1 + 32 * k ≤ 12 * X := by linarith
    have h2 : (t : ℝ) * (t + 1 + 32 * k) ≤ 3 * X * (12 * X) :=
      mul_le_mul ht3 h1 (by positivity) (by positivity)
    nlinarith
  -- the tolerance
  have hτ'0 : 0 < Real.exp (-M) := Real.exp_pos _
  have hττ' : τ ≤ Real.exp (-M) := by
    refine hτle.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have e : ((16 : ℕ) : ℝ) * k / (β * ξ) = 16 * X := by rw [hXdef]; push_cast; ring
    rw [e, hMdef]
    calc (8 * X) ^ 8 ≤ (16 * X) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ (16 * X) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hsmall, htiny⟩ := threshold_bounds hk hβ hX4 hβX hkX ht3 hM3 hE
  have hq := envelope_bounds hk hβ hξ hξ4 ht2 hX4 hξX hkX hkb hβ4 ht3 hM3 hE hn0 hMΛ hΛ2
  -- the Setting at τ'
  have hτn : τ * n ≤ Real.exp (-M) * n := mul_le_mul_of_nonneg_right hττ' (Nat.cast_nonneg n)
  have z' : Setting A Y G B d ρ a w p k Kt β ξ (Real.exp (-M)) :=
    { z with
      short := z.short.trans hτn
      returns := fun v hv => (z.returns v hv).trans hτn }
  obtain ⟨hlow, hsupp⟩ := small_support_at.{u} hk hβ hτ'0 hsmall htiny hq z'
  refine ⟨fun V hV => lt_of_le_of_lt ?_ (hlow V hV), hsupp⟩
  linarith

end Cerny.Effective.B
