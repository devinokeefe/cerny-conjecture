module

public import Cerny.CorrectionDensity
public import Cerny.FanSparseChart

/-!
# Case B, Part 8. Uniform scale selection

The integer N and the fixed terminal cutoff K are chosen before
the number of states and before η. All later estimates are uniform
for θ at least θ₀.
-/

@[expose] public section
noncomputable section

open Filter

namespace Cerny.Margin

/-- The fixed positive powers control all capacities and error probabilities. -/
structure Ledger (s α e ξ θ₀ : ℝ) (N n K : ℕ) : Prop where
  base : Base s N n
  density : Density s α K
  n_large : (1:ℝ) < n
  rate : 0 < θ₀
  cap : K ≤ powerBudget n (ξ / 4)
  width : Low s 1000 (Fan.size n ξ)
  cost : ∀ η : ℝ, η ≤ 1 / (N:ℝ) → Up s 1 ((n:ℝ) ^ η)
  stable : Low s 1000 ((n:ℝ) ^ e)
  change : Up s (-1000) ((n:ℝ) ^ (-e))
  sparse : Up s (-1000) ((n:ℝ) ^ (-(ξ/4)))
  insertion : ∀ θ : ℝ, θ₀ ≤ θ → Up s (-1000) ((n:ℝ) ^ (-(θ/16)))
  mixing : Up s (-(N:ℤ)) ((n:ℝ) ^ (-12:ℝ))
  constant : Code.accumulated (1 + 2 * (K * (2 / α))) (2 * (K * (2 / α))) N ≤ s

variable {s α e ξ θ₀ b : ℝ} {N n K : ℕ}

theorem power_unit (h : Base s N n) (hn : (1:ℝ) < n) (hs : s = (n:ℝ) ^ (1 / (N:ℝ)))
    (hb : 1000 ≤ b * N) : Low s 1000 ((n:ℝ) ^ b) := by
  have hl := h.large
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : 1 / (N:ℝ) * (1000:ℕ) ≤ b := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN]
    norm_num
    exact hb
  refine ⟨h.two, ?_⟩
  have ht := Real.rpow_le_rpow_of_exponent_le hn.le he
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg n), ← hs] at ht
  change s ^ ((1000:ℕ) : ℤ) ≤ _
  rw [zpow_natCast]
  exact ht

theorem Low.reciprocal (h : Low s 1000 ((n:ℝ) ^ b)) :
    Up s (-1000) ((n:ℝ) ^ (-b)) := by
  refine ⟨h.base, by positivity, ?_⟩
  rw [Real.rpow_neg (Nat.cast_nonneg n), zpow_neg]
  exact (inv_le_inv₀ h.pos (zpow_pos h.positive _)).mpr h.bound

theorem Base.mixing (h : Base s N n) (hn : (1:ℝ) < n) :
    Up s (-(N:ℤ)) ((n:ℝ) ^ (-12:ℝ)) := by
  refine ⟨h.two, by positivity, ?_⟩
  rw [zpow_neg, ← h.scale, Real.rpow_neg (Nat.cast_nonneg n)]
  have ht := Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num : (1:ℝ) ≤ 12)
  rw [Real.rpow_one] at ht
  have hp := zero_lt_one.trans hn
  exact (inv_le_inv₀ (hp.trans_le ht) hp).mpr ht

/-- B8.4.19. All growth comparisons needed for the common parameters. -/
theorem eventually_ledger (ha : 0 < α) (he : 0 < e) (hξ : 0 < ξ) (h₀ : 0 < θ₀) :
    ∃ N K : ℕ, 0 < (N:ℝ) ∧ ∀ᶠ n : ℕ in atTop,
      Ledger ((n:ℝ) ^ (1 / (N:ℝ))) α e ξ θ₀ N n K := by
  obtain ⟨K, hk⟩ := exists_nat_gt (16 / α)
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max (max 4096 (1000 / e)) (max (4000 / ξ) (16000 / θ₀)))
  obtain ⟨⟨hN₀, hN₁⟩, hN₂, hN₃⟩ := (show
    (4096 < (N:ℝ) ∧ 1000 / e < N) ∧ 4000 / ξ < N ∧ 16000 / θ₀ < N from
    by simpa only [max_lt_iff] using hN)
  have hp : 0 < (N:ℝ) := by linarith only [hN₀]
  have hg : Tendsto (fun n : ℕ => (n:ℝ) ^ (1 / (N:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 / (N:ℝ))).comp tendsto_natCast_atTop_atTop
  let C := (K:ℝ) * (2 / α)
  refine ⟨N, K, hp, ?_⟩
  filter_upwards [hg.eventually (eventually_ge_atTop (N:ℝ)), hg.eventually
    (eventually_ge_atTop (K:ℝ)), hg.eventually (eventually_ge_atTop (100 / α)),
    hg.eventually (eventually_ge_atTop (Code.accumulated (1 + 2*C) (2*C) N)),
    eventually_gt_atTop 1] with n hn' hk' ht' hc hn
  have hn₁ : (1:ℝ) < n := by exact_mod_cast hn
  let s := (n:ℝ) ^ (1 / (N:ℝ))
  have h : Base s N n := by
    refine ⟨by exact_mod_cast hN₀.le, hn', ?_⟩
    unfold s
    rw [zpow_natCast, ← Real.rpow_mul_natCast (Nat.cast_nonneg n), div_mul_cancel₀ _ hp.ne',
      Real.rpow_one]
  have ha' : Density s α K := ⟨ha, ((div_lt_iff₀ ha).mp hk).le, hk', ht'⟩
  have hz : 1000 ≤ ξ / 4 * N := by linarith only [(div_lt_iff₀ hξ).mp hN₂]
  have hx := power_unit h hn₁ rfl hz
  have hv := power_unit h hn₁ rfl (b := e) (by linarith only [(div_lt_iff₀ he).mp hN₁])
  refine ⟨h, ha', hn₁, h₀, Nat.le_floor ((ha'.sup h).le hx (by decide)), ?_,
    ?_, hv, hv.reciprocal, hx.reciprocal, ?_, h.mixing hn₁, hc⟩
  · exact hx.strengthen ((Real.rpow_le_rpow_of_exponent_le hn₁.le
      (by linarith only [hξ] : ξ/4 ≤ ξ)).trans (Fan.size_lower n ξ))
  · intro η hη
    exact Up.base_bound h.two (by positivity) (Real.rpow_le_rpow_of_exponent_le hn₁.le hη)
  · intro θ hθ
    have hu := mul_le_mul_of_nonneg_right hθ hp.le
    exact (power_unit h hn₁ rfl (b := θ/16)
      (by linarith only [(div_lt_iff₀ h₀).mp hN₃, hu])).reciprocal

end Cerny.Margin
