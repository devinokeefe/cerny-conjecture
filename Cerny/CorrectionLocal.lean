module

public import Cerny.CorrectionLocalSeed
public import Cerny.CorrectionFromSeed

/-!
# Case B, Part 9. The local correction argument

The actual words extending the terminal test have price at most
one plus its price. The prescribed local loss window therefore suffices.
-/

@[expose] public section
noncomputable section

open Filter

namespace Cerny.Local

universe u

/-- B9. The terminal budget supplied by the local chart is enough
for every shift used in Parts 7 and 8. -/
theorem correction_of_seed (seed : HasSeed.{u}) : Correction.{u} := by
  intro α β θ₀ hα hβ h₀ ht
  obtain ⟨e, ξ, he, _, hξ, _, hseed⟩ := seed α β θ₀ hα hβ h₀ ht
  obtain ⟨N, K, hN, hledger⟩ := Margin.eventually_ledger hα he hξ h₀
  refine ⟨min θ₀ (1 / (N:ℝ)), lt_min h₀ (by positivity), ?_⟩
  intro η _ hη
  filter_upwards [hledger, hseed] with n z hq
  intro ι _ A P U w h θ hθ hθ' hg
  obtain ⟨hu, hv⟩ := le_min_iff.mp hη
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

end Cerny.Local
