module

public import Cerny.CorrectionScaleTimes
public import Cerny.CorrectionScaleEndpoint
public import Cerny.RecordsPrescribed
public import Cerny.PhaseUniformCost

/-!
# S1. The physical chart up to the first drop

The local drop theorem is already discharged. The hypotheses below
are just the profile data obtained from a hypothetical obstruction.
-/

public section

open Filter
open scoped Topology

namespace Cerny.Scale

universe u

variable {S : Sequence.{u}} {D : S.ProfileDrop}
    {q : (j : ℕ) → Point (S.Letter j)} {ρ : ℝ}

theorem Common.chart_density (c : Common D q ρ) :
    Tendsto (fun j => S.wordDensity j (q j).B) atTop (𝓝 D.x) := by
  obtain ⟨h, hh, hp⟩ := exists_between D.left_lt
  have hl := (D.first.regular hh hp).tendsto_budget
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl c.density
  · filter_upwards [c.good, c.short h hh] with j g ht
    unfold Sequence.density Sequence.wordDensity
    rw [g.select.optimal]
    exact div_le_div_of_nonneg_right ((S.A j).rankR_antitone (g.short.trans ht))
      (Nat.cast_nonneg _)
  filter_upwards [c.good] with j g
  unfold Sequence.density Sequence.wordDensity
  rw [g.select.optimal]
  exact div_le_div_of_nonneg_right ((S.A j).rankR_antitone g.select.left)
    (Nat.cast_nonneg _)

/-- S1. The same family attains the starting density and admits
prescribed losses. The power and multiplier estimates are simultaneous
over each closed subinterval of the true first plateau. -/
theorem physical_result (D : S.ProfileDrop) :
    ∃ (ρ : ℝ) (q : (j : ℕ) → Point (S.Letter j)) (i : ℕ → ℕ) (α : ℝ → ℝ),
      Routed D.extended q ρ ∧ TimeProfile D.extended q ρ i α ∧
      Tendsto (fun j => S.wordDensity j (q j).B) atTop (𝓝 D.x) ∧
      (∀ h δ : ℝ, 2 < h → 0 < δ → δ < 1 → h + 2 * δ < D.firstEnd →
        ∀ᶠ j in atTop, Prescribed (S.A j) (q j).B (powerBudget (S.n j) h)
          (powerBudget (S.n j) (1 - δ)) ((S.n j:ℝ)^(2 - ρ/2))) ∧
      (∀ ε : ℝ, 0 < ε →
        ∀ᶠ j in atTop, ∀ h : ℝ, 2 + ε ≤ h → h ≤ D.firstEnd - ε →
          ∀ K : ℕ, 1 ≤ K → (K:ℝ) ≤ (S.n j:ℝ) ^ (ε / 4) →
            (q j).Charged (S.A j) ρ D.firstEnd (ε/2) h K) := by
  obtain ⟨ρ, q, i, α, hc, ht⟩ := physical_times D.extended
  have c := hc.toCommon
  refine ⟨ρ, q, i, α, hc, ht, c.chart_density,
    fun _ _ hh hd hd' hp => c.prescribed hh hd hd' hp, ?_⟩
  intro ε he
  filter_upwards [c.uniform_cost (half_pos he)] with j hj
  intro h hh hp K hk hk'
  rw [show ε / 4 = ε / 2 / 2 by ring] at hk'
  exact hj h (by linarith only [hh, he])
    (by rw [D.extended_first]; linarith only [hp, he]) K hk hk'

end Cerny.Scale
