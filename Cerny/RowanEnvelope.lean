module

public import Cerny.RowanWindow
public import Cerny.RowanPhysical

/-!
# Rowan (8). One common window for every route, selector, and price
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Filter Real

structure Envelope (n k t : ℕ) (β ξ τ R₀ : ℝ) : Prop where
  limits : Limits n (powerBudget n (2-ξ)) (β/4) (32*k) ((n:ℝ)^ξ)
  power : (n:ℝ)^2 < ((n:ℝ)^ξ)^t
  constant : multiplier t ^ t ≤ n
  large : (k+2:ℝ)*(t+1) ≤ (n:ℝ)^ξ
  price : (k+2:ℝ) ≤ (n:ℝ)^(ξ/2)
  tiny : 1/τ ≤ (n:ℝ)^ξ
  growth : R₀ ≤ (n:ℝ)^ξ

variable {n k t : ℕ} {β ξ τ R₀ : ℝ}

theorem eventually_envelope (hβ : 0 < β) (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4)
    (ht : 2 < ξ*t) (k : ℕ) (τ R₀ : ℝ) :
    ∀ᶠ n : ℕ in atTop, Envelope n k t β ξ τ R₀ := by
  have hg : Tendsto (fun n : ℕ => (n:ℝ)^ξ) atTop atTop :=
    (tendsto_rpow_atTop hξ).comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => (n:ℝ)^(ξ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ξ/2)).comp tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_limits (R := 32*k) (by positivity : 0 < β/4) hξ hξ',
    hn.eventually (eventually_gt_atTop 1),
    hn.eventually (eventually_ge_atTop (multiplier t ^ t)),
    hg.eventually (eventually_ge_atTop ((k+2:ℝ)*(t+1))),
    hh.eventually (eventually_ge_atTop (k+2:ℝ)),
    hg.eventually (eventually_ge_atTop (1/τ)),
    hg.eventually (eventually_ge_atTop R₀)]
    with n q hn' hc hl hp hm hr
  refine ⟨q, ?_, hc, hl, hp, hm, hr⟩
  rw [← rpow_mul_natCast (Nat.cast_nonneg n), ← rpow_two]
  exact rpow_lt_rpow_of_exponent_lt hn' ht

namespace Envelope

variable (q : Envelope n k t β ξ τ R₀)

include q

theorem display {p : ℝ} (hp : 0 ≤ p) (h : p * (n:ℝ)^(2-ξ/2) ≤ 1) :
    p * powerBudget n (2-ξ) * (k+2:ℝ) ≤ 1 := calc
  _ ≤ p * (n:ℝ)^(2-ξ) * (n:ℝ)^(ξ/2) := by
    have hl := powerBudget_le (n := n) (2-ξ)
    have hk := q.price
    gcongr
  _ = p * (n:ℝ)^(2-ξ/2) := by
    rw [mul_assoc, ← rpow_add (zero_lt_one.trans_le q.limits.nonempty)]
    ring_nf
  _ ≤ _ := h

theorem base (hτ : 0 < τ) : 1 ≤ τ * n := by
  rw [mul_comm]
  exact (div_le_iff₀ hτ).mp (q.tiny.trans q.limits.states)

theorem release {m d : ℕ} (hτ : 0 < τ) (hm : m ≤ n)
    (hd : d * (n:ℝ)^ξ ≤ m) :
    (d:ℝ) ≤ τ * n := by
  have hl := mul_le_mul_of_nonneg_left q.tiny (Nat.cast_nonneg d)
  have h := hl.trans (hd.trans (Nat.cast_le.mpr hm))
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hτ, mul_comm (n:ℝ)] at h
  exact h

end Envelope
end Cerny.Rowan
