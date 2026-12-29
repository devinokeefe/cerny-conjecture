module

public import Cerny.CorrectionFromSeed

/-!
# Case B, Parts 5–8. The correction bound

The allowed price exponent is chosen after the lower bound on θ
and before n, the alphabet, the automaton, its price and its witness.
-/

@[expose] public section
noncomputable section

open Filter

namespace Cerny

universe u

/-- B8.4.21. The uniform conclusion of the correction argument. -/
theorem correctionBound : CorrectionBound.{u} := by
  intro α β θ₀ hα hβ h₀
  by_cases ht : θ₀ ≤ 1 / 100000
  · obtain ⟨e, ξ, he, _, hξ, _, hseed⟩ := Chart.eventually_seed.{u} hα hβ h₀ ht
    obtain ⟨N, K, hN, hledger⟩ := Margin.eventually_ledger hα he hξ h₀
    refine ⟨min θ₀ (1 / (N:ℝ)), lt_min h₀ (by positivity), ?_⟩
    intro η _ hη
    obtain ⟨n₀, hs⟩ := eventually_atTop.mp (hledger.and hseed)
    refine ⟨n₀, ?_⟩
    intro n hn ι _ A P w h θ hθ hθ' hg
    obtain ⟨z, hq⟩ := hs n hn
    obtain ⟨hu, hv⟩ := le_min_iff.mp hη
    obtain ⟨Ω, _, d, W, ⟨q⟩⟩ := hq ι A η P w hu h θ hθ hθ'.le hg
    have hp := zero_le_one.trans h.one_le
    have hc := Selector.initial_cost (a := 18 * θ₀) z.n_large
      (by linarith only [hu, h₀]) hp h.price_le
    exact q.contradiction z h.strong h.sync h.dense hθ (div_nonneg hp (sq_nonneg _)) hc
      (z.cost η hv) (fun v _ i => h.opt.loss_append (v ++ W i ++ q.terminal.ℓ))
  · refine ⟨1, zero_lt_one, ?_⟩
    intro η _ _
    refine ⟨0, ?_⟩
    intro n _ ι _ A P w h θ hθ hθ' _
    exact ht (hθ.trans hθ'.le)

end Cerny
