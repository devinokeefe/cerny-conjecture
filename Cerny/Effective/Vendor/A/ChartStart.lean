module

public import Cerny.ChartStart
public import Cerny.Effective.Vendor.A.ChartWindow
public import Cerny.Effective.Vendor.A.ChartPhase

/-!
# Case B, Part 6.1. The phase image

Modified copy of `Cerny/ChartStart.lean`: `eventually_phase_image` becomes `phase_image_at`,
with exponent `stableExp δ θmin` and the size conditions of `stable_image_at` and
`phase_laws_at` as hypotheses.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Chart

open Cerny Cerny.Chart

universe u

variable {δ θmin : ℝ}

theorem phase_image_at (hδ : 0 < δ) (hmin : 0 < θmin) (ht : θmin ≤ 1 / 100000) {n : ℕ}
    (hn : 2 ≤ n) (hsbig : 22 ≤ (n : ℝ) ^ (stableExp δ θmin / 2))
    (hidx : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (stableExp δ θmin / 2) ∧ n ≤ 2 ^ (2 ^ i))
    (hbig : 32 < (n : ℝ) ^ (θmin / 16 / 2))
    (hcost : (growthSteps θmin : ℝ) ≤ (n : ℝ) ^ (θmin / 16 / 2))
    (hgain : 2 / δ ≤ (n : ℝ) ^ (θmin / 16 / 2)) :
    ∀ (α : Type u) (A : DFA α (Fin n)) (β η P : ℝ) (w : List α),
      η ≤ θmin → A.PhaseInput δ β η P w →
      ∀ θ : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
      WholeInsertion A (mapBudget n θ) (insertionBudget n θ) ((n : ℝ) ^ (-(θ / 16))) ∧
      HasMixer A (mixerBudget n θ) ((n : ℝ) ^ (-12 : ℝ)) ∧
      A.Protected (A.fullImage w) (protectionBudget n θmin) ∧
      Nonempty (StableImage A (A.fullImage w) (mixerBudget n θ)
        (protectionBudget n θmin) ((n : ℝ) ^ stableExp δ θmin)) := by
  have hs := stable_image_at.{u} hδ hmin ht (by omega) hsbig hidx
  have hl := phase_laws_at.{u} hδ hmin hn hbig hcost hgain
  intro α A β η P w hη h θ hθ hθ' hg
  obtain ⟨hi, hm⟩ := hl α A β η P w hη h θ hθ hθ' hg
  have hp := zero_le_one.trans h.one_le
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hcost := Selector.initial_cost (a := 18 * θmin) hn'
    (by linarith only [hη, hmin]) hp h.price_le
  have hprotect := h.opt.protected_image (div_nonneg hp (sq_nonneg _)) hcost
  have htime : mixerBudget n θ ≤ powerBudget n (2 - 19 * θmin) := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le hn'.le (by linarith only [hmin, hθ])
  exact ⟨hi, hm, hprotect, hs α A _ _ h.strong h.dense hprotect htime hm⟩

end Cerny.Effective.Chart
