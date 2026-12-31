module

public import Cerny.Effective.A.Phase
public import Cerny.Effective.A.Correction
public import Cerny.Effective.Vendor.A.LocalPhase
public import Cerny.Effective.Vendor.A.CorrectionLocal
public import Cerny.Effective.Vendor.A.LocalInput
public import Cerny.Effective.Vendor.A.LocalDrop

/-!
# The local drop with explicit constants

`local_drop_at` is `Cerny.Effective.local_drop_explicit` with `K = K₂ (43 + K₂)`, `K₂ = 64 K_F + 64`,
where `K_F` is the constant of `fans_explicit`. It follows `Cerny.Local.drop`:
`drop_of_exclusion (exclusion_of_bounds phase (correction_of_seed eventually_seed))`, through the
single-size copies `drop_at`, `exclusion_at`, `local_phase_at` and `correction_local_at`.

The phase cutoff is `a = selectorMin α ≥ expo 42 α`, the correction runs at `θ₀ = a`, and the
price exponent is `η = 6ρ` with `ρ = expo K α · expo K β`, the drop exponent. The size
conditions come from `selectorSizes_of_big` and `seedSizes_of_big` at the threshold
`big K ρ`, since `ρ ≤ ξ^4/2^53` for the fan exponent `ξ = seedFan K_F α β a`.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny Cerny.Effective Cerny.Effective.Selector Cerny.Effective.Chart Cerny.Effective.Margin
  Cerny.Effective.Local

universe u

/-- The polynomial loss `(α β expo 42 α expo 42 β / K₂)^K₂` is below `ξ^4/2^53`. -/
theorem drop_poly_le {KF : ℕ} (hKF : 0 < KF) {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    (α * β * (expo 42 α * expo 42 β) / ((64 * KF + 64 : ℕ) : ℝ)) ^ (64 * KF + 64) ≤
      seedFan KF α β (selectorMin α) ^ 4 / 2 ^ 53 := by
  set a := selectorMin α with ha_def
  set K := 64 * KF + 64 with hK
  set u := α * β * (expo 42 α * expo 42 β) with hu
  set y := α * β * (a / 32) / KF with hy
  set z := u / (K : ℝ) with hz
  have hKF1 : (1 : ℝ) ≤ KF := by exact_mod_cast hKF
  have ha0 : 0 < a := selectorMin_pos α
  have hKr : (K : ℝ) = 64 * KF + 64 := by rw [hK]; push_cast; ring
  have he1 : expo 42 α ≤ a := expo_le_selectorMin hα hα1
  have he2 : expo 42 β ≤ 1 := expo_le_one hβ
  have hp1 := expo_pos 42 α
  have hp2 := expo_pos 42 β
  have hαβ : 0 < α * β := mul_pos hα hβ
  have hαβ1 : α * β ≤ 1 := by nlinarith
  have hu0 : 0 < u := by rw [hu]; positivity
  have hua : u ≤ α * β * a := by
    rw [hu]
    have : expo 42 α * expo 42 β ≤ a := by
      calc expo 42 α * expo 42 β ≤ a * 1 := mul_le_mul he1 he2 hp2.le ha0.le
        _ = a := mul_one a
    exact mul_le_mul_of_nonneg_left this hαβ.le
  have hu1 : u ≤ 1 := by
    have ha1 : a ≤ 1 := by
      rw [ha_def]; unfold selectorMin
      exact (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))).trans (by norm_num)
    nlinarith
  have hz0 : 0 < z := by rw [hz]; positivity
  have hzy : z ≤ y := by
    rw [hz, hy, div_le_div_iff₀ (by rw [hKr]; positivity) (by positivity), hKr]
    have h1 : u * KF ≤ α * β * a * KF := mul_le_mul_of_nonneg_right hua (by positivity)
    nlinarith
  have hz2 : z ≤ 1 / 2 := by
    rw [hz, div_le_iff₀ (by rw [hKr]; positivity), hKr]; nlinarith
  have hsplit : K = 4 * KF + 53 + (60 * KF + 11) := by rw [hK]; ring
  have e4 : seedFan KF α β a ^ 4 = y ^ (4 * KF) := by
    unfold seedFan; rw [← pow_mul, mul_comm KF 4]
  rw [e4, hsplit, pow_add, pow_add]
  have h1 : z ^ (4 * KF) ≤ y ^ (4 * KF) := pow_le_pow_left₀ hz0.le hzy _
  have h2 : z ^ 53 ≤ (1 / 2) ^ 53 := pow_le_pow_left₀ hz0.le hz2 _
  have h3 : z ^ (60 * KF + 11) ≤ 1 := pow_le_one₀ hz0.le (by linarith)
  have p1 : 0 ≤ z ^ (4 * KF) := by positivity
  have p2 : 0 ≤ z ^ 53 := by positivity
  have p3 : 0 ≤ z ^ (60 * KF + 11) := by positivity
  calc z ^ (4 * KF) * z ^ 53 * z ^ (60 * KF + 11) ≤ z ^ (4 * KF) * z ^ 53 * 1 := by gcongr
    _ ≤ y ^ (4 * KF) * (1 / 2) ^ 53 * 1 := by gcongr
    _ = y ^ (4 * KF) / 2 ^ 53 := by ring

theorem local_drop_at {KF : ℕ} (hKF : 0 < KF) (hF : FansExplicit.{u} KF) :
    LocalDropExplicit.{u} ((64 * KF + 64) * (42 + (64 * KF + 64) + 1)) := by
  intro α β hα hα1 hβ hβ1 n hn ι _ A hsc hsy hcl s H hH h0 h1 hgap hd
  set K₂ := 64 * KF + 64 with hK₂
  set K := K₂ * (42 + K₂ + 1) with hK
  have hK₂0 : 0 < K₂ := by omega
  have hK3 : 3 ≤ K := by rw [hK]; nlinarith
  have hK2 : 2 ≤ K := le_trans (by norm_num) hK3
  have hKK : KF ≤ K := by rw [hK, hK₂]; nlinarith
  set ρ := expo K α * expo K β with hρ_def
  have hρ0 : 0 < ρ := mul_pos (expo_pos _ _) (expo_pos _ _)
  set a := selectorMin α with ha_def
  have ha0 : 0 < a := selectorMin_pos α
  have ha1 : a ≤ 1 / 200000 := by
    rw [ha_def]; unfold selectorMin
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have ht : a ≤ 1 / 100000 := by linarith only [ha1]
  obtain ⟨hξ, hξ1, -, -, -, -, hξy, -⟩ :=
    seedFan_facts hKF hα hα1 hβ hβ1 ha0 (by linarith only [ha1])
  set ξ := seedFan KF α β a with hξ_def
  have hρξ : ρ ≤ ξ ^ 4 / 2 ^ 53 :=
    (poly_expo_le (K₁ := 42) hK₂0 hα hα1 hβ).trans (drop_poly_le hKF hα hα1 hβ hβ1)
  have hξ4 : ξ ^ 4 ≤ ξ := pow_le_self_of_le_one hξ.le hξ1 (by norm_num)
  have hρ1 : ρ ≤ 1 := by
    have : ξ ^ 4 / 2 ^ 53 ≤ 1 := by
      rw [div_le_one (by norm_num)]; linarith only [hξ4, hξ1]
    linarith only [hρξ, this]
  -- the size conditions of the correction half, at the threshold `big K ρ`
  have SC := seedSizes_of_big hKF hK2 hKK hα hα1 hβ hβ1 ha0 ht hρ0
    (hρξ.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))) hn
  -- the size conditions of the phase half
  have hξa : ξ ≤ α * β * a / 32 := by
    have hKF1 : (1 : ℝ) ≤ KF := by exact_mod_cast hKF
    refine hξy.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ α * β * (a / 32) := by positivity
    have h2 : α * β * (a / 32) * 32 ≤ α * β * a / 32 * KF * 32 := by
      have : α * β * (a / 32) = α * β * a / 32 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hKF1) (by norm_num)
    linarith only [h2]
  have hρS : 6 * ρ ≤ a * α * β / 400000000 := by
    have e : α * β * a = a * α * β := by ring
    rw [e] at hξa
    have : 6 * (ξ ^ 4 / 2 ^ 53) ≤ a * α * β / 400000000 := by
      have := mul_pos (mul_pos ha0 hα) hβ
      rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith only [hξ4, hξa, hξ, this]
    linarith only [hρξ, this]
  have SS := selectorSizes_of_big hK2 hα hα1 hβ hβ1 hρ0
    (by linarith only [hρS, hρ0]) hn
  -- the price exponent `η = 6ρ`
  set η := 6 * ρ with hη_def
  have hroomC : η ≤ ξ / 2 ^ 21 / 6 := by
    have : 6 * (ξ ^ 4 / 2 ^ 53) ≤ ξ / 2 ^ 21 / 6 := by
      rw [mul_div_assoc', div_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith only [hξ4, hξ]
    rw [hη_def]; linarith only [hρξ, this]
  obtain ⟨hu, hv⟩ := SC.room η hroomC
  have hph := local_phase_at.{u} hα hβ (SS.room η hρS) SS.n1 SS.h₀ SS.h₁ SS.h₂ SS.hD SS.hx
    SS.hy SS.hD' SS.h₂' SS.h₈
  have hco := correction_local_at.{u} hKF hF hα hα1 hβ hβ1 ha0 ht hu hv SC.n2 SC.sbig SC.idx
    SC.big32 SC.gcost SC.gain SC.idx3 SC.cbig SC.large SC.ratio SC.rare SC.tcost SC.fan SC.scale
    SC.sb SC.ledger
  have hex := exclusion_at le_rfl hph hco
  have he6 : η / 6 = ρ := by rw [hη_def]; ring
  have h12 : 12 ≤ (n : ℝ) ^ (η / 6) := by
    rw [he6]
    refine twelve_le_exp_three.trans
      (exp_le_rpow_of_big' (K := K) (le_trans (by norm_num) hK3) hρ0 hρ1 hρ0 ?_ hn)
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK3
    nlinarith only [this, hρ0]
  have hdrop := drop_at hex (by have := SS.n1; omega) h12
  rw [he6] at hdrop
  exact hdrop ι A hsc hsy hcl s H hH h0 h1 hgap hd

end Cerny.Effective
