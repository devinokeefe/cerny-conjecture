module

public import Cerny.RecordsPriceBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Part 1.6. Power budgets for the finite iteration

For any fixed positive δ, we use an iteration with 2^i ≤ n^δ but
2^(2^i) ≥ n. This weaker bound on the number of iterations suffices for
the finite quantified priced exclusion. All comparisons involving floors
are retained.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Cerny.RankGrowth

theorem eventually_iteration_index {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ δ ∧ n ≤ 2 ^ (2 ^ i) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk' : (1 : ℝ) ≤ δ * k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hk).le
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2 ^ k)))
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hp.eventually (eventually_ge_atTop (M * 2 : ℝ))]
    with n hn hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.one_le_rpow hn1 hδ.le
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near hl (by norm_num : (1 : ℝ) < 2)
  refine ⟨i, hi, ?_⟩
  rw [pow_succ] at hi'
  have hm : M ≤ 2 ^ i := by
    have hm' : (M : ℝ) ≤ (2 : ℝ) ^ i := by linarith only [hi', hn']
    exact_mod_cast hm'
  have he : ((↑(2 ^ i : ℕ) : ℝ) ^ k) / (2 : ℝ) ^ (2 ^ i) < 1 / 2 ^ k := hM _ hm
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_pow] at he
  have hle : (n : ℝ) ≤ (2 : ℝ) ^ (2 ^ i) := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (δ * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hk'
      _ = ((n : ℝ) ^ δ) ^ k := Real.rpow_mul_natCast (Nat.cast_nonneg _) _ _
      _ ≤ ((2 : ℝ) ^ i * 2) ^ k := pow_le_pow_left₀ (by positivity) hi'.le _
      _ ≤ _ := he.le
  exact_mod_cast hle

theorem price_budget_bounds {n : ℕ} {δ ζ : ℝ} (hn : 2 ≤ (n : ℝ))
    (hδ : δ ≤ 1 / 4) (hT : 40 ≤ (n : ℝ) ^ (δ / 2))
    (hζ : 2 ≤ ζ * (n : ℝ) ^ (δ / 2)) :
    let s := ⌊(n : ℝ) ^ (2 + δ)⌋₊
    let H := ⌊(n : ℝ) ^ (3 - δ / 2)⌋₊
    s ≤ H ∧ 20 * (n : ℝ) ≤ (n : ℝ) ^ δ / (n : ℝ) ^ 2 * H ∧
      2 * (H : ℝ) ≤ ζ * (n : ℝ) ^ 3 := by
  intro s H
  let T := (n : ℝ) ^ (δ / 2)
  let Y := (n : ℝ) ^ (3 - δ / 2)
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have he : T * T = (n : ℝ) ^ δ := by
    unfold T
    rw [← Real.rpow_add hn0, add_halves]
  have hy : Y * T = (n : ℝ) ^ 3 := by
    unfold Y T
    rw [← Real.rpow_add hn0, sub_add_cancel]
    norm_cast
  have hy' : 2 ≤ Y := by
    have hm := Real.rpow_le_rpow_of_exponent_le hn1
      (show (1 : ℝ) ≤ 3 - δ / 2 by linarith)
    rw [Real.rpow_one] at hm
    exact hn.trans hm
  have hlow : Y ≤ 2 * (H : ℝ) := by
    have hfloor : Y < (H : ℝ) + 1 := Nat.lt_floor_add_one Y
    linarith only [hfloor, hy']
  have hupp : (H : ℝ) ≤ Y := Nat.floor_le (by linarith only [hy'])
  refine ⟨Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hT (pow_nonneg hn0.le 3)
    have h2 := mul_le_mul_of_nonneg_left hlow (sq_nonneg T)
    change (40 : ℝ) * (n : ℝ) ^ 3 ≤ T * (n : ℝ) ^ 3 at h1
    rw [← he]
    linarith only [h1, h2, congrArg (fun z : ℝ => T * z) hy]
  · rw [← hy]
    change 2 ≤ ζ * T at hζ
    linarith only [hupp, mul_le_mul_of_nonneg_left hζ (show 0 ≤ Y by linarith only [hy'])]

theorem price_cost_bound {n i ℓ : ℕ} {δ η : ℝ} (hn : 1 ≤ (n : ℝ))
    (hδ : 0 < δ) (hη : 4 * δ ≤ η) (hT : 40 ≤ (n : ℝ) ^ (δ / 2))
    (hi : (2 : ℝ) ^ i ≤ (n : ℝ) ^ δ)
    (hb : (n : ℝ) ^ δ / (n : ℝ) ^ 2 * ℓ ≤
      2 * ((n : ℝ) ^ δ / (n : ℝ) ^ 2) * (2 : ℝ) ^ i *
        ((⌊(n : ℝ) ^ (2 + δ)⌋₊ : ℝ) + (n : ℝ) ^ 2) + 1) :
    1 + (n : ℝ) ^ δ * ℓ / (n : ℝ) ^ 2 ≤ (n : ℝ) ^ η := by
  let X := (n : ℝ) ^ δ
  have hn0 : (0 : ℝ) < n := by linarith
  have hX : 40 ≤ X := hT.trans
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hδ]))
  have hX0 : 0 < X := by linarith only [hX]
  have hs : (⌊(n : ℝ) ^ (2 + δ)⌋₊ : ℝ) + (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 * X := by
    have hf := Nat.floor_le (by positivity : 0 ≤ (n : ℝ) ^ (2 + δ))
    rw [Real.rpow_add hn0, Real.rpow_two] at hf
    change (⌊(n : ℝ) ^ (2 + δ)⌋₊ : ℝ) + (n : ℝ) ^ 2 ≤ _
    have he : (n : ℝ) ^ (2 + δ) = (n : ℝ) ^ 2 * X := by
      rw [Real.rpow_add hn0, Real.rpow_two]
    rw [he]
    change (⌊(n : ℝ) ^ 2 * X⌋₊ : ℝ) ≤ (n : ℝ) ^ 2 * X at hf
    linarith only [hf, mul_le_mul_of_nonneg_left (show 1 ≤ X by linarith) (sq_nonneg (n : ℝ))]
  have hl : 2 * (X / (n : ℝ) ^ 2) * (2 : ℝ) ^ i ≤ 2 * (X / (n : ℝ) ^ 2) * X :=
    mul_le_mul_of_nonneg_left hi (by positivity)
  have ht := mul_le_mul hl hs (by positivity) (by positivity)
  have he : 2 * (X / (n : ℝ) ^ 2) * X * (2 * (n : ℝ) ^ 2 * X) = 4 * X ^ 3 := by
    field_simp
    ring
  rw [he] at ht
  have hpow : X ^ 4 ≤ (n : ℝ) ^ η := by
    unfold X
    rw [← Real.rpow_mul_natCast hn0.le]
    apply Real.rpow_le_rpow_of_exponent_le hn
    norm_num
    linarith
  have h1 : 1 ≤ X ^ 3 := one_le_pow₀ (by linarith)
  have h2 := mul_le_mul_of_nonneg_right hX (pow_nonneg hX0.le 3)
  rw [← div_mul_eq_mul_div]
  apply le_trans _ hpow
  change X / (n : ℝ) ^ 2 * ℓ ≤ 2 * (X / (n : ℝ) ^ 2) * (2 : ℝ) ^ i *
    ((⌊(n : ℝ) ^ (2 + δ)⌋₊ : ℝ) + (n : ℝ) ^ 2) + 1 at hb
  linarith only [hb, ht, h1, h2]

end Cerny.RankGrowth
