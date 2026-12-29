module

public import Cerny.ChartLowGrowth
public import Cerny.Selector

/-!
# Case B, Part 6.1. Input to the chart construction

The price assumption is used only to protect the original image up to
the physical growth budget. The preceding theorem also applies to an
image for which this protection was established by a local argument.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Chart

universe u

theorem eventually_phase_laws {δ θmin : ℝ} (hδ : 0 < δ) (hmin : 0 < θmin) :
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type u) (A : DFA α (Fin n)) (β η P : ℝ) (w : List α),
      η ≤ θmin → A.PhaseInput δ β η P w →
      ∀ θ : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
      WholeInsertion A ⌊(n : ℝ) ^ (2 - 20 * θ)⌋₊
        ⌊(n : ℝ) ^ (1 + θ / 16)⌋₊ ((n : ℝ) ^ (-(θ / 16))) ∧
      HasMixer A ⌊(n : ℝ) ^ (2 - 20 * θ + 2 * (θ / 16))⌋₊ ((n : ℝ) ^ (-12 : ℝ)) := by
  filter_upwards [eventually_lowGrowth_laws.{u} hδ hmin, eventually_gt_atTop 1] with n hn hn'
  intro α A β η P w hη h θ ht ht' hg
  have hp := zero_le_one.trans h.one_le
  have hcost := Selector.initial_cost (n := n) (a := 20 * θ)
    (by exact_mod_cast hn') (by linarith only [hη, hmin, ht]) hp h.price_le
  exact hn α A (A.fullImage w) h.strong h.dense θ ht ht' hg
    (h.opt.protected_image (div_nonneg hp (sq_nonneg _)) hcost)

end Cerny.Chart
