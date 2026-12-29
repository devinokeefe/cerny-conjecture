module

public import Cerny.RecordsPrescribedPoint
public import Cerny.RecordsPrescribedScale

/-!
# S1. Prescribed rank loss on the common first plateau chart

The chart is independent of h, δ and the requested drop. The error
and the permissible range of drops use the same integer bound.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Scale.Common

universe u

variable {S : Sequence.{u}} {D : S.ProfileDrop} {q : (j : ℕ) → Point (S.Letter j)}
    {ρ h δ : ℝ} (c : Common D q ρ)

include c

theorem prescribed (hh : 2 < h) (hd : 0 < δ) (hd' : δ < 1) (hp : h + 2 * δ < D.p) :
    ∀ᶠ j in atTop,
      Prescribed (S.A j) (q j).B (powerBudget (S.n j) h) (powerBudget (S.n j) (1 - δ))
        ((S.n j : ℝ) ^ (2 - ρ / 2)) := by
  have hr := c.positive
  filter_upwards [c.good, c.short h hh, c.short (2 + ρ / 4) (by linarith only [hr]),
    c.small (by linarith only [hh, hd]) hp,
    S.grows.eventually (eventually_horizons (show 0 ≤ h by linarith only [hh]) hd hd' hr)]
    with j hg ht ht' hs hz
  obtain ⟨hh', hl, hb⟩ := hz
  have hcost := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht')
    (by norm_num : (0 : ℝ) ≤ 12)).trans hb
  exact hg.prescribed (D.strict j).1.connected (S.real_size_pos j) ht hh' hs hl hcost

end Cerny.Scale.Common
