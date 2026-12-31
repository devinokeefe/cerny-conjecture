module

public import Cerny.CorrectionLedger

/-!
# Case B, Part 8. Uniform scale selection

Modified copy of `Cerny/CorrectionLedger.lean`: `eventually_ledger` becomes `ledger_at`. The
integers of his `exists_nat_gt` choices are fixed as `ledgerCut α = ⌊16/α⌋ + 1` and
`ledgerCount e ξ θ₀ = ⌊max (max 4096 (1000/e)) (max (4000/ξ) (16000/θ₀))⌋ + 1`, and the five
inputs of `filter_upwards` become hypotheses. `Ledger`, `power_unit`, `Low.reciprocal` and
`Base.mixing` are used from the original.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Margin

open Cerny Cerny.Margin

variable {α e ξ θ₀ : ℝ}

/-- The terminal cutoff `K` of `Cerny.Margin.eventually_ledger`. -/
def ledgerCut (α : ℝ) : ℕ := ⌊16 / α⌋₊ + 1

/-- The integer `N` of `Cerny.Margin.eventually_ledger`. -/
def ledgerCount (e ξ θ₀ : ℝ) : ℕ :=
  ⌊max (max 4096 (1000 / e)) (max (4000 / ξ) (16000 / θ₀))⌋₊ + 1

/-- B8.4.19 at one size. -/
theorem ledger_at (ha : 0 < α) (he : 0 < e) (hξ : 0 < ξ) (h₀ : 0 < θ₀) {n : ℕ}
    (hn' : (ledgerCount e ξ θ₀ : ℝ) ≤ (n : ℝ) ^ (1 / (ledgerCount e ξ θ₀ : ℝ)))
    (hk' : (ledgerCut α : ℝ) ≤ (n : ℝ) ^ (1 / (ledgerCount e ξ θ₀ : ℝ)))
    (ht' : 100 / α ≤ (n : ℝ) ^ (1 / (ledgerCount e ξ θ₀ : ℝ)))
    (hc : Code.accumulated (1 + 2 * ((ledgerCut α : ℝ) * (2 / α)))
      (2 * ((ledgerCut α : ℝ) * (2 / α))) (ledgerCount e ξ θ₀) ≤
        (n : ℝ) ^ (1 / (ledgerCount e ξ θ₀ : ℝ)))
    (hn : 1 < n) :
    Ledger ((n:ℝ) ^ (1 / (ledgerCount e ξ θ₀ : ℝ))) α e ξ θ₀ (ledgerCount e ξ θ₀) n
      (ledgerCut α) := by
  set K := ledgerCut α with hK_def
  set N := ledgerCount e ξ θ₀ with hN_def
  have hk : 16 / α < K := by
    rw [hK_def]; unfold ledgerCut; push_cast; exact Nat.lt_floor_add_one _
  have hN : max (max 4096 (1000 / e)) (max (4000 / ξ) (16000 / θ₀)) < (N : ℝ) := by
    rw [hN_def]; unfold ledgerCount; push_cast; exact Nat.lt_floor_add_one _
  obtain ⟨⟨hN₀, hN₁⟩, hN₂, hN₃⟩ := (show
    (4096 < (N:ℝ) ∧ 1000 / e < N) ∧ 4000 / ξ < N ∧ 16000 / θ₀ < N from
    by simpa only [max_lt_iff] using hN)
  have hp : 0 < (N:ℝ) := by linarith only [hN₀]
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

end Cerny.Effective.Margin
