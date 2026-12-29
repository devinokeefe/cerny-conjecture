module

public import Cerny.CaseALargeSupport

/-! # The final selector still has linear rank after the first short readout -/

public section
namespace Cerny.Model

open Filter

universe u
variable {S : Sequence.{u}}

theorem eventually_live (P : CaseASequence S) (r : P.PreTwo) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ i in atTop,
      α*(S.n i:ℝ) ≤ ((S.A i).act ((S.A i).fullImage (r.first.a i))
        (r.selector.D i)).card := by
  have ht := (S.subcubic_power (show (2:ℝ) < 3 by norm_num)).add
    (S.subcubic_power (show 3-r.selector.θ < 3 by linarith only [r.selector.positive]))
  have hp : P.D.ζ < P.D.profile.terminal := by
    linarith only [P.D.ζ_pos, P.D.terminal_bounds.1]
  refine ⟨P.D.ζ,P.D.ζ_pos,?_⟩
  filter_upwards [P.D.profile.eventually_density_gt ht hp, r.short, r.selector.length]
      with i hi ha hd
  have hc := ha.trans (powerBudget_mono (S.real_size_one i)
    (show 2-20*r.ξ ≤ 2 by linarith only [r.margin]))
  have hw := Nat.add_le_add hc (Nat.le_floor hd)
  rw [← List.length_append] at hw
  rw [← DFA.fullImage_append]
  exact ((lt_div_iff₀ (S.real_size_pos i)).mp hi).le.trans
    (Nat.cast_le.mpr ((S.A i).minRank_le hw))

end Cerny.Model
