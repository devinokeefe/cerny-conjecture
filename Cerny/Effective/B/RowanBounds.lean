module

public import Cerny.Effective.Vendor.B.RowanSmall
public import Cerny.Effective.Gauge

/-!
# Explicit bounds for the constants of the stopped product

The modified copies in `Cerny/Effective/Vendor/B/` name the tolerance and the growth factor of
`Cerny.Rowan.small_support`: `Trial.iterTau`, `Trial.iterR` (one per level of
`Trial.level`), then `routeTau k t`, `routeR k t` with `c = 2^{-(t+1)}`, `B = 2k`,
`v₀ = 1/(100k)` and `m = t` levels. Each level multiplies the working threshold by
`c/(16B)`. So `routeTau k t ≥ exp(-E)/(6k)` and `routeR k t ≤ 44800 k² exp(2E)` with
`E = (t+1) + 100k + t(t+1+32k)`, that is `τ = 2^{-O(t²)} k^{-O(t)}`.
-/

@[expose] public section

namespace Cerny.Effective.B

open Cerny Cerny.Rowan Cerny.Effective.Rowan Cerny.Effective.Rowan.Trial

theorem levelT_eq {B c v : ℝ} (hB : 1 ≤ B) (hc0 : 0 < c) (hc : c ≤ 1) (hv0 : 0 < v)
    (hv : v ≤ 1) : levelT B c v = c * v / (16 * B) := by
  unfold levelT levelE levelS
  have hcv : c * v ≤ 1 := by nlinarith
  have h1 : min 1 (c * v / 2 / 4) = c * v / 8 := by
    rw [min_eq_right] <;> [ring; linarith]
  rw [h1, min_eq_right]
  · field_simp
    ring
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hc0 hv0]

theorem levelR_le {B c v : ℝ} (hB : 1 ≤ B) (hc0 : 0 < c) (hc : c ≤ 1) (hv0 : 0 < v)
    (hv : v ≤ 1) : levelR B c v ≤ 6400 * (B ^ 2 + B + 1) / (c * v) ^ 2 := by
  have hcv0 : 0 < c * v := mul_pos hc0 hv0
  have hcv : c * v ≤ 1 := by nlinarith
  have hsq : (c * v) ^ 2 ≤ c * v := by nlinarith
  have hsq0 : 0 < (c * v) ^ 2 := by positivity
  unfold levelR
  rw [levelT_eq hB hc0 hc hv0 hv]
  have he : levelE c v = c * v / 8 := by
    unfold levelE levelS
    rw [min_eq_right] <;> [ring; linarith]
  rw [he]
  unfold levelA levelS
  refine max_le ?_ (max_le ?_ ?_)
  · rw [one_div_div, div_le_div_iff₀ hcv0 hsq0]
    nlinarith
  · rw [div_div_eq_mul_div, div_le_div_iff₀ hcv0 hsq0]
    nlinarith
  · apply le_of_eq
    field_simp
    ring

/-- Bounds after `m` levels: the threshold, the tolerance and the growth factor are
controlled by `μ = v₀ (c/(16B))^m`. -/
theorem iter_bounds {B c v₀ : ℝ} (hB : 1 ≤ B) (hc0 : 0 < c) (hc : c ≤ 1) (hv0 : 0 < v₀)
    (hv : v₀ ≤ 1) (m : ℕ) :
    v₀ * (c / (16 * B)) ^ m ≤ iterT B c v₀ m ∧ iterT B c v₀ m ≤ v₀ ∧
      c * (v₀ * (c / (16 * B)) ^ m) / 2 ≤ iterTau B c v₀ m ∧
      iterR B c v₀ m ≤ 6400 * (B ^ 2 + B + 1) / (c * (v₀ * (c / (16 * B)) ^ m)) ^ 2 := by
  have hq0 : 0 < c / (16 * B) := by positivity
  have hq1 : c / (16 * B) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hX : 1 ≤ 6400 * (B ^ 2 + B + 1) := by nlinarith
  induction m with
  | zero =>
    simp only [pow_zero, mul_one]
    refine ⟨le_rfl, le_rfl, ?_, ?_⟩
    · change c * v₀ / 2 ≤ 1
      nlinarith
    · change (1 : ℝ) ≤ _
      have hcv : c * v₀ ≤ 1 := by nlinarith
      have hcv2 : (c * v₀) ^ 2 ≤ 1 := by nlinarith [mul_pos hc0 hv0]
      rw [le_div_iff₀ (by positivity)]
      linarith
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    set μ := v₀ * (c / (16 * B)) ^ m with hμ
    set T := iterT B c v₀ m
    have hμ0 : 0 < μ := by positivity
    have hT0 : 0 < T := hμ0.trans_le h1
    have hT1 : T ≤ 1 := h2.trans hv
    have e1 : v₀ * (c / (16 * B)) ^ (m + 1) = μ * (c / (16 * B)) := by
      rw [pow_succ, ← mul_assoc]
    have hμq : μ * (c / (16 * B)) ≤ μ := mul_le_of_le_one_right hμ0.le hq1
    have hμq0 : 0 < μ * (c / (16 * B)) := by positivity
    have eT : iterT B c v₀ (m + 1) = c * T / (16 * B) := levelT_eq hB hc0 hc hT0 hT1
    rw [e1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eT, show c * T / (16 * B) = T * (c / (16 * B)) by ring]
      exact mul_le_mul_of_nonneg_right h1 hq0.le
    · rw [eT, show c * T / (16 * B) = T * (c / (16 * B)) by ring]
      exact (mul_le_of_le_one_right hT0.le hq1).trans h2
    · change _ ≤ min (iterTau B c v₀ m) (c * T / 2)
      refine le_min ?_ ?_
      · exact le_trans (by nlinarith) h3
      · nlinarith
    · change max (iterR B c v₀ m) (levelR B c T) ≤ _
      have hmono : 6400 * (B ^ 2 + B + 1) / (c * μ) ^ 2 ≤
          6400 * (B ^ 2 + B + 1) / (c * (μ * (c / (16 * B)))) ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hμq hc0.le) 2
      refine max_le (h4.trans hmono) ?_
      refine (levelR_le hB hc0 hc hT0 hT1).trans (le_trans ?_ hmono)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hc0.le) 2

/-- The exponent `E` of the stopped product with `t` levels and integer ratio `k`. -/
noncomputable def routeE (k t : ℕ) : ℝ := (t + 1) + 100 * k + t * (t + 1 + 32 * k)

theorem routeE_ge {k t : ℕ} (hk : 1 ≤ k) : 100 ≤ routeE k t := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold routeE
  have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

/-- `exp(-E)` is below `c μ_t` for the parameters of `route_exclusion`. -/
theorem route_base {k t : ℕ} (hk : 1 ≤ k) :
    Real.exp (-routeE k t) ≤
      1 / (2 : ℝ) ^ (t + 1) * (tolerance k * (1 / (2 : ℝ) ^ (t + 1) / (16 * (2 * k))) ^ t) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (2 : ℝ) ^ (t + 1) ≤ Real.exp (t + 1) := by
    have h := Real.add_one_le_exp 1
    calc (2 : ℝ) ^ (t + 1) ≤ Real.exp 1 ^ (t + 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ = Real.exp (t + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hc : Real.exp (-(t + 1 : ℝ)) ≤ 1 / (2 : ℝ) ^ (t + 1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h2
  have hv : Real.exp (-(100 * k : ℝ)) ≤ tolerance k := by
    unfold tolerance
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (100 * k : ℝ)])
  have hq : Real.exp (-(t + 1 + 32 * k : ℝ)) ≤ 1 / (2 : ℝ) ^ (t + 1) / (16 * (2 * k)) := by
    rw [div_div, Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    rw [Real.exp_add]
    have h32 : (16 * (2 * k) : ℝ) ≤ Real.exp (32 * k) := by
      linarith [Real.add_one_le_exp (32 * k : ℝ)]
    calc (2 : ℝ) ^ (t + 1) * (16 * (2 * k)) ≤ Real.exp (t + 1) * Real.exp (32 * k) :=
          mul_le_mul h2 h32 (by positivity) (by positivity)
      _ = _ := rfl
  have hqt : Real.exp (-(t * (t + 1 + 32 * k) : ℝ)) ≤
      (1 / (2 : ℝ) ^ (t + 1) / (16 * (2 * k))) ^ t := by
    calc Real.exp (-(t * (t + 1 + 32 * k) : ℝ)) = Real.exp (-(t + 1 + 32 * k : ℝ)) ^ t := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hq t
  have e : Real.exp (-routeE k t) = Real.exp (-(t + 1 : ℝ)) *
      (Real.exp (-(100 * k : ℝ)) * Real.exp (-(t * (t + 1 + 32 * k) : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    unfold routeE
    ring_nf
  rw [e]
  exact mul_le_mul hc (mul_le_mul hv hqt (by positivity) (tolerance_pos hk).le)
    (by positivity) (by positivity)

/-- Lower bound for the tolerance of `route_exclusion`. -/
theorem routeTau_ge {k t : ℕ} (hk : 1 ≤ k) :
    Real.exp (-routeE k t) / (6 * k) ≤ routeTau k t := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB : (1 : ℝ) ≤ 2 * k := by linarith
  have hc0 : (0 : ℝ) < 1 / 2 ^ (t + 1) := by positivity
  have hc1 : (1 : ℝ) / 2 ^ (t + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hv1 : tolerance k ≤ 1 := by
    unfold tolerance; rw [div_le_one (by positivity)]; linarith
  obtain ⟨_, _, h3, _⟩ := iter_bounds hB hc0 hc1 (tolerance_pos hk) hv1 t
  have hb := route_base (t := t) hk
  have hE := routeE_ge (t := t) hk
  have hsmall : Real.exp (-routeE k t) ≤ 1 / 16 := by
    calc Real.exp (-routeE k t) ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 16 := by
        rw [Real.exp_neg, one_div]
        apply inv_anti₀ (by norm_num)
        linarith [Real.add_one_le_exp (100 : ℝ)]
  unfold routeTau finiteTau
  refine le_min ?_ ?_
  · calc Real.exp (-routeE k t) / (6 * k) ≤ Real.exp (-routeE k t) :=
          div_le_self (by positivity) (by linarith)
      _ ≤ 1 / 16 := hsmall
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3' : Real.exp (-routeE k t) / 2 ≤ Trial.iterTau (2 * k) (1 / 2 ^ (t + 1)) (tolerance k) t :=
      le_trans (by linarith) h3
    nlinarith [Real.exp_pos (-routeE k t)]

/-- Upper bound for the growth factor of `route_exclusion`. -/
theorem routeR_le {k t : ℕ} (hk : 1 ≤ k) :
    routeR k t ≤ 44800 * k ^ 2 * Real.exp (2 * routeE k t) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hB : (1 : ℝ) ≤ 2 * k := by linarith
  have hc0 : (0 : ℝ) < 1 / 2 ^ (t + 1) := by positivity
  have hc1 : (1 : ℝ) / 2 ^ (t + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hv1 : tolerance k ≤ 1 := by
    unfold tolerance; rw [div_le_one (by positivity)]; linarith
  obtain ⟨_, _, _, h4⟩ := iter_bounds hB hc0 hc1 (tolerance_pos hk) hv1 t
  have hb := route_base (t := t) hk
  unfold routeR finiteR
  refine h4.trans ?_
  have he : Real.exp (2 * routeE k t) = 1 / Real.exp (-routeE k t) ^ 2 := by
    rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]; push_cast; ring_nf
  rw [he, mul_one_div]
  apply div_le_div₀ (by positivity) (by nlinarith) (by positivity)
  exact pow_le_pow_left₀ (by positivity) hb 2

end Cerny.Effective.B
