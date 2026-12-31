module

public import Cerny.FanLimit
public import Cerny.Effective.Vendor.B.FanPoly

/-!
# Case B, Part 5. Uniform power-sized fans

A single positive exponent ξ is chosen before the number of states,
the alphabet, the ordered pair and the automaton. The proof only uses
the prescribed positive lower bounds on density and congruence size.

Modified copy: `eventually_growth`, `eventually_cost` and `eventually_fans` become
`growth_at`, `cost_at` and `fans_at`, with their size conditions as hypotheses. The
exponent of `eventually_cost` is named `costXi τ r = τ/(2(costExp r + 1))`, and the
reciprocal `r` of `exists_reciprocal` becomes an argument. `size`, `size_lower`,
`exists_reciprocal` and `longer` are used from the original.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Fan

open Cerny Cerny.Fan

universe u

variable {ξ τ β α : ℝ} {n k r : ℕ}

/-- B5.2.12. A small power of the number of states suffices to
dominate the number of required multiplicative star steps. -/
theorem growth_at (hn : 0 < n) (h : Real.log n / (n : ℝ) ^ ξ < Real.log (9 / 8)) :
    (n : ℝ) < (9 / 8 : ℝ) ^ size n ξ := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 9 / 8)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (Real.log_lt_log_iff hn' (by positivity)).mp
  rw [Real.log_pow]
  have h₁ := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) ^ ξ)).mp h
  rw [mul_comm] at h₁
  exact h₁.trans_le (mul_le_mul_of_nonneg_right (size_lower _ _) hp.le)

/-- The fan exponent of `eventually_cost`. -/
def costXi (τ : ℝ) (r : ℕ) : ℝ := τ / (2 * (GrowthAt.costExp r + 1 : ℝ))

theorem costXi_pos (hτ : 0 < τ) (r : ℕ) : 0 < costXi τ r := by
  unfold costXi; positivity

/-- B5.2.13. The polynomial multiplier fits any prescribed positive
power budget by reducing the fan exponent once. -/
theorem cost_at (r : ℕ) (hτ : 0 < τ) (hb : 2 ≤ (n : ℝ) ^ costXi τ r) (hn : 0 < n) :
    cost r (size n (costXi τ r)) * n ≤ ⌊(n : ℝ) ^ (1 + τ)⌋₊ := by
  have hk := GrowthAt.cost_bound r
  set k := GrowthAt.costExp r
  set ξ := costXi τ r with hξdef
  have hξ : 0 < ξ := costXi_pos hτ r
  have he : (ξ + ξ) * k ≤ τ := by
    have he' : ξ * (2 * (k + 1 : ℝ)) = τ := div_mul_cancel₀ _ (by positivity)
    linarith
  have hn' := (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 2 ≤ size n ξ := by
    have h₀ := hb.trans (size_lower n ξ)
    exact_mod_cast h₀
  have hsize : (size n ξ : ℝ) ≤ (n : ℝ) ^ (ξ + ξ) := by
    rw [Real.rpow_add hn']
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ)^ξ)).le.trans (by nlinarith)
  have hbound : (cost r (size n ξ) : ℝ) ≤ (n : ℝ)^τ := by
    refine (Nat.cast_le.mpr (hk _ hs)).trans ?_
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hsize k).trans ?_
    rw [← Real.rpow_mul_natCast hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ he
  apply Nat.le_floor
  rw [Nat.cast_mul, Real.rpow_add hn', Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left hbound hn'.le

/-- B5.2.14. The all-pair power version, including all large targets R,
with no change of exponent at a later pair or target. -/
theorem fans_at (hβ : 0 < β) (hr : 0 < r)
    (hd : ∀ n h : ℕ, α * n ≤ (h : ℝ) → n ≤ h * r)
    (hl : cost r (size n (costXi τ r)) * n ≤ ⌊(n : ℝ) ^ (1 + τ)⌋₊)
    (hs : (n : ℝ) < (9 / 8 : ℝ) ^ size n (costXi τ r)) (hk : (cut r : ℝ) / β < n) :
      ∀ (ι : Type u) (A : DFA ι (Fin n)) (R : Finset (Fin n)),
        A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
        α * n ≤ (R.card : ℝ) → A.Protected R ⌊(n : ℝ) ^ (1 + τ)⌋₊ →
        n ≤ R.card * r ∧
        ∀ x y, x ≠ y → A.FanAt x y R (size n (costXi τ r)) ⌊(n : ℝ) ^ (1 + τ)⌋₊ := by
  intro ι A R hconn hsync hc hR hp
  have hdense := hd _ _ hR
  have ht : (cut r : ℝ) < β * n := (div_lt_iff₀' hβ).mp hk
  refine ⟨hdense, ?_⟩
  intro x y hne
  have hlen : cost r (size n (costXi τ r)) * Fintype.card (Fin n) ≤ ⌊(n : ℝ) ^ (1 + τ)⌋₊ :=
    by simpa using hl
  exact longer (fan_polynomial hconn hsync hc hr (by simpa using hdense)
    (by simpa using ht) (by simpa using hs) (hp.mono hlen) hne) hlen

end Cerny.Effective.Fan
