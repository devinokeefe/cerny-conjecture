module

public import Cerny.PhaseBound
public import Cerny.Effective.Vendor.A.SelectorReady

/-!
# Case B, Parts 2–4. Uniform growth conclusion

Modified copy of `Cerny/PhaseBound.lean`: `phaseBound` becomes `phaseBound_at`, at one size
`n`, with `θmin = selectorMin α`, any `η ≤ selectorMin α / 200`, and the size conditions of
`selector_ready_at` in place of `n₀`.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny Cerny.Effective.Selector Cerny.Effective.Phase.Scales

universe u

/-- B.4.59. Every globally priced input in the stated range admits a
phase with explicitly sublinear logarithmic transformation count. -/
theorem phaseBound_at {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    (hη' : η ≤ selectorMin α / 200) {n : ℕ} (hn : 1 < n)
    (h₀ : 8 ≤ (n : ℝ) ^ selectorMin α) (h₁ : 32 / α < (n : ℝ) ^ selectorMin α)
    (h₂ : 4 / (α * β) < (n : ℝ) ^ selectorMin α)
    (hD : ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ (selectorMin α / 200))
    (hx : 1000000 ≤ (n : ℝ) ^ (selectorMin α / 200))
    (hy : 1 / α ≤ (n : ℝ) ^ (selectorMin α / 200))
    (hD' : ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ (selectorMin α / 40))
    (h₂' : 2 ≤ (n : ℝ) ^ (selectorMin α / 40)) (h₈ : 8 / α ≤ (n : ℝ) ^ (selectorMin α / 40)) :
    ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P : ℝ) (w : List ι),
      A.PhaseInput α β η P w →
      ∃ θ : ℝ, selectorMin α ≤ θ ∧ θ < 1 / 100000 ∧ A.LowGrowthAt θ := by
  intro ι inst A P w h
  obtain ⟨θ, hθ, hθ', size, hp, hw, hr, S, d, c, hd, hc⟩ :=
    selector_ready_at.{u} hα hβ hη hη' hn h₀ h₁ h₂ hD hx hy hD' h₂' h₈ ι A P w h
  exact ⟨θ, hθ, hθ', size.priced_growth rfl rfl ((selectorMin_pos α).le.trans hθ) h.one_le hp hw hr
    S h.strong h.sync hd hc h.opt⟩

end Cerny.Effective
