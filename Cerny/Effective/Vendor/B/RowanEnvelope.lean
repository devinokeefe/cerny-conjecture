module

public import Cerny.RowanEnvelope
public import Cerny.Effective.Vendor.B.RowanWindow

/-!
# Rowan (8). One common window for every route, selector, and price

Modified copy: `eventually_envelope` becomes `envelope_at`, with the size
conditions of its `filter_upwards` (and those of `limits_at`) as hypotheses.
The structure `Envelope` and its lemmas are used from the original.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Rowan

open Cerny Cerny.Rowan

open Real

variable {n k t : ℕ} {β ξ τ R₀ : ℝ}

theorem envelope_at (hβ : 0 < β) (hξ' : ξ ≤ 1/4) (ht : 2 < ξ*t)
    (hr : 10 ≤ (n:ℝ)^ξ) (hc : 16384*((32*k:ℝ)+2)/(β/4) + 16 ≤ (n:ℝ)^ξ)
    (h₄ : 2*log 4 ≤ (n:ℝ)^ξ) (hlog : log n / (n:ℝ)^ξ < 1/2) (hnα : 1/(β/4) < n)
    (hn' : 1 < (n:ℝ)) (hcst : multiplier t ^ t ≤ n) (hl : (k+2:ℝ)*(t+1) ≤ (n:ℝ)^ξ)
    (hp : (k+2:ℝ) ≤ (n:ℝ)^(ξ/2)) (hm : 1/τ ≤ (n:ℝ)^ξ) (hR : R₀ ≤ (n:ℝ)^ξ) :
    Envelope n k t β ξ τ R₀ := by
  have hn₁ : 1 ≤ n := by exact_mod_cast hn'.le
  have q := limits_at (R := 32*k) (by positivity : 0 < β/4) hξ' hn₁ hr hc h₄ hlog hnα
  refine ⟨q, ?_, hcst, hl, hp, hm, hR⟩
  rw [← rpow_mul_natCast (Nat.cast_nonneg n), ← rpow_two]
  exact rpow_lt_rpow_of_exponent_lt hn' ht

end Cerny.Effective.Rowan
