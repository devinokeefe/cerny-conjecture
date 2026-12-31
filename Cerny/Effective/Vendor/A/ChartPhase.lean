module

public import Cerny.ChartPhase
public import Cerny.Effective.Vendor.A.ChartLowGrowth

/-!
# Case B, Part 6.1. The phase laws

Modified copy of `Cerny/ChartPhase.lean`: `eventually_phase_laws` becomes `phase_laws_at`,
with the size conditions of `lowGrowth_laws_at` as hypotheses (`1 < n` follows from `2 ≤ n`).
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Chart

open Cerny Cerny.Chart

universe u

theorem phase_laws_at {δ θmin : ℝ} (hδ : 0 < δ) (hmin : 0 < θmin) {n : ℕ} (hn : 2 ≤ n)
    (hbig : 32 < (n : ℝ) ^ (θmin / 16 / 2))
    (hcost : (growthSteps θmin : ℝ) ≤ (n : ℝ) ^ (θmin / 16 / 2))
    (hgain : 2 / δ ≤ (n : ℝ) ^ (θmin / 16 / 2)) :
    ∀ (α : Type u) (A : DFA α (Fin n)) (β η P : ℝ) (w : List α),
      η ≤ θmin → A.PhaseInput δ β η P w →
      ∀ θ : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
      WholeInsertion A ⌊(n : ℝ) ^ (2 - 20 * θ)⌋₊
        ⌊(n : ℝ) ^ (1 + θ / 16)⌋₊ ((n : ℝ) ^ (-(θ / 16))) ∧
      HasMixer A ⌊(n : ℝ) ^ (2 - 20 * θ + 2 * (θ / 16))⌋₊ ((n : ℝ) ^ (-12 : ℝ)) := by
  have hl := lowGrowth_laws_at.{u} hδ hmin hn hbig hcost hgain
  have hn' : 1 < n := by omega
  intro α A β η P w hη h θ ht ht' hg
  have hp := zero_le_one.trans h.one_le
  have hcost := Selector.initial_cost (n := n) (a := 20 * θ)
    (by exact_mod_cast hn') (by linarith only [hη, hmin, ht]) hp h.price_le
  exact hl α A (A.fullImage w) h.strong h.dense θ ht ht' hg
    (h.opt.protected_image (div_nonneg hp (sq_nonneg _)) hcost)

end Cerny.Effective.Chart
