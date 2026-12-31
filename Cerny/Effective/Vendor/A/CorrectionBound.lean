module

public import Cerny.CorrectionBound
public import Cerny.Effective.Vendor.A.FanSparseChart
public import Cerny.Effective.Vendor.A.CorrectionLedger

/-!
# Case B, Parts 5–8. The correction bound

Modified copy of `Cerny/CorrectionBound.lean`: `correctionBound` becomes `correctionBound_at`,
at one size `n`, in the case `θ₀ ≤ 1/100000` (the other case is empty). The exponents are
`e = stableExp α θ₀ / 3` and `ξ = seedFan K α β θ₀`; the allowed price exponents are
`η ≤ min θ₀ (1/N)` with `N = ledgerCount e ξ θ₀`; the size conditions of `seed_at` and
`ledger_at` replace `n₀`. The fans come from the interface `FansExplicit K`.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective

open Cerny Cerny.Margin Cerny.Effective Cerny.Effective.Chart Cerny.Effective.Margin

universe u

/-- B8.4.21 at one size. -/
theorem correctionBound_at {K : ℕ} (hK : 0 < K) (hF : FansExplicit.{u} K) {α β θ₀ η : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (h₀ : 0 < θ₀)
    (ht : θ₀ ≤ 1 / 100000) (hu : η ≤ θ₀)
    (hv : η ≤ 1 / (ledgerCount (stableExp α θ₀ / 3) (seedFan K α β θ₀) θ₀ : ℝ)) {n : ℕ}
    (hn : 2 ≤ n) (hsbig : 22 ≤ (n : ℝ) ^ (stableExp α θ₀ / 2))
    (hidx : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (stableExp α θ₀ / 2) ∧ n ≤ 2 ^ (2 ^ i))
    (hbig : 32 < (n : ℝ) ^ (θ₀ / 16 / 2))
    (hcost : (growthSteps θ₀ : ℝ) ≤ (n : ℝ) ^ (θ₀ / 16 / 2))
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
    (hz : Ledger ((n:ℝ) ^ (1 / (ledgerCount (stableExp α θ₀ / 3) (seedFan K α β θ₀) θ₀ : ℝ)))
      α (stableExp α θ₀ / 3) (seedFan K α β θ₀) θ₀
      (ledgerCount (stableExp α θ₀ / 3) (seedFan K α β θ₀) θ₀) n (ledgerCut α)) :
    ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P : ℝ) (w : List ι),
      A.PhaseInput α β η P w →
      ∀ θ : ℝ, θ₀ ≤ θ → θ < 1 / 100000 → A.LowGrowthAt θ → False := by
  have hq := seed_at.{u} hK hF hα hα1 hβ hβ1 h₀ ht hn hsbig hidx hbig hcost hgain hi hcbig hlarge
    hratio hrare htcost hfan hscale hsb
  intro ι _ A P w h θ hθ hθ' hg
  obtain ⟨Ω, _, d, W, ⟨q⟩⟩ := hq ι A η P w hu h θ hθ hθ'.le hg
  have hp := zero_le_one.trans h.one_le
  have hc := Selector.initial_cost (a := 18 * θ₀) hz.n_large
    (by linarith only [hu, h₀]) hp h.price_le
  exact q.contradiction hz h.strong h.sync h.dense hθ (div_nonneg hp (sq_nonneg _)) hc
    (hz.cost η hv) (fun v _ i => h.opt.loss_append (v ++ W i ++ q.terminal.ℓ))

end Cerny.Effective
