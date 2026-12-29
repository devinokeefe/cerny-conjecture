module

public import Cerny.CorrectionScaleSelection
public import Cerny.CorrectionScaleCommon
public import Cerny.PhaseLossLimit
public import Cerny.Local

/-!
# S1. The physical time inequalities at all exponents

One chart family and one subsequence suffice simultaneously.
Writing α(h) for the normalized logarithmic loss limit, the
time exponent is h + 1 − α(h).
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Cerny.Scale

universe u

variable {S : Sequence.{u}}

/-- All real observations are included in the simultaneous convergence. -/
structure TimeProfile (D : S.ProfileDrop) (q : (j : ℕ) → Point (S.Letter j))
    (ρ : ℝ) (i : ℕ → ℕ) (α : ℝ → ℝ) : Prop where
  strict : StrictMono i
  monotone : Monotone α
  loss : ∀ h : ℝ, Tendsto (fun j => (q (i j)).logLoss (S.A (i j)) h) atTop (𝓝 (α h))
  time : ∀ h k : ℝ, 2 < h → h ≤ k → k < D.p →
    D.p ≤ k + 1 - α k ∧ k + 1 - α k ≤ h + 1 - α h ∧ h + 1 - α h ≤ 3 - ρ

theorem Common.time_profile {D : S.ProfileDrop} {q : (j : ℕ) → Point (S.Letter j)}
    {ρ : ℝ} (c : Common D q ρ) : ∃ i α, TimeProfile D q ρ i α := by
  obtain ⟨i, α, hi, hm, ha⟩ := monotone_selection
    (F := fun j => (q j).logLoss (S.A j))
    (fun j => (q j).logLoss_mono _) (fun j => (q j).logLoss_mem _)
  refine ⟨i, α, hi, hm, ha, ?_⟩
  intro h k hh hk hp
  exact ⟨c.time_lower (hh.trans_le hk) hp hi.tendsto_atTop (ha k),
    c.time_compare hh hk hp hi.tendsto_atTop (ha h) (ha k),
    c.time_upper hh (hk.trans_lt hp) hi.tendsto_atTop (ha h)⟩

/-- S1. The construction of the common chart and time profile now
uses the proved local drop, with no additional price assumption. -/
theorem physical_times (D : S.ProfileDrop) :
    ∃ (ρ : ℝ) (q : (j : ℕ) → Point (S.Letter j)) (i : ℕ → ℕ) (α : ℝ → ℝ),
      Routed D q ρ ∧ TimeProfile D q ρ i α := by
  obtain ⟨ρ, q, hq⟩ := exists_routed D Local.drop
  obtain ⟨i, α, ha⟩ := hq.toCommon.time_profile
  exact ⟨ρ, q, i, α, hq, ha⟩

end Cerny.Scale
