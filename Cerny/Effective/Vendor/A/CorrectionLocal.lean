module

public import Cerny.CorrectionLocal
public import Cerny.Effective.Vendor.A.LocalSeed
public import Cerny.Effective.Vendor.A.CorrectionLedger

/-!
# Case B, Part 9. The local correction argument

Modified copy of `Cerny/CorrectionLocal.lean`: `correction_of_seed` (the statement
`Correction`) becomes `correction_local_at`, at one size `n`, for `θ₀ ≤ 1/100000`. The seed is
`local_seed_at` (with fans from `FansExplicit K`), the ledger is a `Ledger` at `n` with
`N = ledgerCount e ξ θ₀` (from `ledger_at`), and the price exponents are `η ≤ min θ₀ (1/N)`.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Local

open Cerny Cerny.Margin Cerny.Effective Cerny.Effective.Chart Cerny.Effective.Margin

universe u

theorem correction_local_at {K : ℕ} (hK : 0 < K) (hF : FansExplicit.{u} K) {α β θ₀ η : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (h₀ : 0 < θ₀)
    (ht : θ₀ ≤ 1 / 100000) (hu : η ≤ θ₀)
    (hv : η ≤ 1 / (ledgerCount (stableExp α θ₀ / 3) (seedFan K α β θ₀) θ₀ : ℝ)) {n : ℕ}
    (hn2 : 2 ≤ n) (hsbig : 22 ≤ (n : ℝ) ^ (stableExp α θ₀ / 2))
    (hidx : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (stableExp α θ₀ / 2) ∧ n ≤ 2 ^ (2 ^ i))
    (hbig : 32 < (n : ℝ) ^ (θ₀ / 16 / 2))
    (hgcost : (growthSteps θ₀ : ℝ) ≤ (n : ℝ) ^ (θ₀ / 16 / 2))
    (hgain : 2 / α ≤ (n : ℝ) ^ (θ₀ / 16 / 2))
    (hi : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (stableExp α θ₀ / 3) ∧ n ≤ 2 ^ (2 ^ i))
    (hcbig : 6 ≤ (n : ℝ) ^ (stableExp α θ₀ / 3))
    (hlarge : 1 / α < (n : ℝ) ^ (stableExp α θ₀ / 3))
    (hratio : 2 * (443 + 2 / α) ≤ (n : ℝ) ^ (stableExp α θ₀ / 3))
    (hrare : (2 : ℝ) ^ controlCount α * (1 + 2 / (α / 100 * α)) ≤
      (n : ℝ) ^ (stableExp α θ₀ / 3))
    (htcost : 400 / α ≤ (n : ℝ) ^ θ₀)
    (hfan : big K (α * β * (θ₀ / 32) / K) ≤ n)
    (hscale : Real.exp 1 * (⌈(K : ℝ) / α⌉₊ : ℕ) ≤ (n : ℝ) ^ (seedFan K α β θ₀ / 2))
    (hsb : 32 < (n : ℝ) ^ (θ₀ / 32))
    (z : Ledger ((n:ℝ) ^ (1 / (ledgerCount (stableExp α θ₀ / 3) (seedFan K α β θ₀) θ₀ : ℝ)))
      α (stableExp α θ₀ / 3) (seedFan K α β θ₀) θ₀
      (ledgerCount (stableExp α θ₀ / 3) (seedFan K α β θ₀) θ₀) n (ledgerCut α)) :
    ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P U : ℝ) (w : List ι),
      A.LocalInput α β η P U w →
      ∀ θ : ℝ, θ₀ ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ → False := by
  have hq := local_seed_at.{u} hK hF hα hα1 hβ hβ1 h₀ ht hn2 hsbig hidx hbig hgcost hgain hi
    hcbig hlarge hratio hrare htcost hfan hscale hsb
  intro ι _ A P U w h θ hθ hθ' hg
  obtain ⟨Ω, _, d, W, q, hbudget⟩ := hq ι A η P U w hu h θ hθ hθ' hg
  have hp := zero_le_one.trans h.one_le
  have hc := Selector.initial_cost (a := 18 * θ₀) z.n_large
    (by linarith only [hu, h₀]) hp h.price_le
  have hp' := div_nonneg hp (sq_nonneg (n:ℝ))
  refine q.contradiction z h.strong h.sync h.dense hθ hp' hc (z.cost η hv) ?_
  intro v hv i
  apply h.loss
  have hbefore := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.add_le_add hv (q.mixer_length i))) hp').trans_lt (q.protect hp' hc)
  rw [List.length_append, List.length_append, Nat.cast_add, mul_add]
  linarith only [hbefore, hbudget]

end Cerny.Effective.Local
