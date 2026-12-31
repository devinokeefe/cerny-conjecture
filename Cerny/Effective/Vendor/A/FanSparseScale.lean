module

public import Cerny.FanSparseLimit

/-!
# Case B, Part 6.2. Power parameters for the common sparse law

Modified copy of one declaration of `Cerny/FanSparseLimit.lean`.
`Fan.eventually_scale` becomes `sparse_scale_at`, with the three inputs of `filter_upwards` as
hypotheses. `SparseScale`, `twice_budget` and `SparseScale.sparse_mixer` are used from the
original.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Fan

open Cerny Cerny.Fan Cerny.Chart

variable {n : ℕ} {ξ θ₀ : ℝ}

/-- B6.2.12. The required margins hold uniformly over the phase exponent. -/
theorem sparse_scale_at (r : ℕ) (h₀ : 0 < θ₀) (hξ : 0 < ξ)
    (he : Real.exp 1 * r ≤ (n : ℝ) ^ (ξ / 2)) (hb : 32 < (n : ℝ) ^ (θ₀ / 32)) (hn : 2 ≤ n) :
    ∀ θ : ℝ, θ₀ ≤ θ → θ ≤ 1 / 100000 → SparseScale n r θ₀ θ ξ := by
  intro θ hθ ht
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have hbig : (2 : ℝ) ≤ (n : ℝ) ^ (θ₀ / 32) := by linarith
  have hfan : n ≤ powerBudget n (1 + θ₀ / 32) := by
    apply Nat.le_floor
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁
      (by linarith : (1 : ℝ) ≤ 1 + θ₀ / 32)
  have hs : insertionBudget n θ ≤ mapBudget n θ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith))
  have hr : powerBudget n (1 + θ₀ / 32) + n ≤ insertionBudget n θ := by
    have := twice_budget hn₁ hbig (by linarith : θ₀ / 32 + (1 + θ₀ / 32) ≤ 1 + θ / 16)
    unfold insertionBudget
    omega
  refine ⟨hn₂, hθ, h₀, ht, Nat.le_floor ?_, hb.trans_le ?_, he, hfan, hr, hs,
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)), ?_⟩
  · rw [Nat.cast_one]
    exact Real.one_le_rpow hn₁ (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  · have hh : 2 * mapBudget n θ ≤ protectionBudget n θ₀ :=
      twice_budget hn₁ hbig (by linarith)
    omega

end Cerny.Effective.Fan
