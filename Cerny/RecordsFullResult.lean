module

public import Cerny.RecordsFullInput
public import Cerny.CorrectionScaleResult

/-!
# S1 to S2. Uniform inputs on each closed interior interval

A single mixer and chart work throughout the interval. Access length
is at most n^(2+η) for each fixed positive η on a suitable tail.
-/

@[expose] public section

open Filter

namespace Cerny.Scale.Routed

universe u

variable {S : Sequence.{u}} {D : S.ProfileDrop}
    {q : (j : ℕ) → Point (S.Letter j)} {ρ η α δ : ℝ} (c : Routed D q ρ)

include c

theorem cost (hη : 0 < η) :
    ∀ᶠ j in atTop, 2 * (q j).T ≤ powerBudget (S.n j) (2 + η) := by
  have ht : Tendsto (fun j => (S.n j : ℝ) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hη)).comp S.size_tendsto
  filter_upwards [c.good, c.short (2 + η / 2) (by linarith only [hη]),
    ht.eventually (eventually_ge_atTop 2)] with j hg hh hn
  have htwo : ((2 : ℕ) : ℝ) ≤ (S.n j : ℝ) ^ (η / 2) := by simpa using hn
  refine (Nat.mul_le_mul_left 2 (hg.short.trans hh)).trans ?_
  exact (Point.budget_mul (S.real_size_pos j) htwo _).trans
    (powerBudget_mono (S.real_size_one j) (by linarith))

theorem full_input (hα : α < D.x) (hd : 0 < δ) :
    ∀ᶠ j in atTop,
      ∃ (Ω : Type) (_ : Fintype Ω) (p : FiniteLaw Ω) (W : Ω → List (S.Letter j)),
        ∀ h : ℝ, 2 + 2 * δ ≤ h → h + 2 * δ ≤ D.p →
          FullInput (S.A j) (q j).B (powerBudget (S.n j) h) (2 * (q j).T)
            ((S.A j).activeLoss (q j).B (2 * powerBudget (S.n j) h))
            ((S.A j).activeLoss (q j).B (q j).T) α δ p W := by
  have ht : Tendsto (fun j => (S.n j : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hd)).comp S.size_tendsto
  filter_upwards [c.access, c.toCommon.uniform_cost hd, ht.eventually (eventually_ge_atTop 2),
    c.toCommon.chart_density.eventually (lt_mem_nhds hα)] with j ha hz hn hm
  obtain ⟨Ω, hΩ, p, W, a⟩ := ha
  refine ⟨Ω, hΩ, p, W, ?_⟩
  intro h hl hu
  have z := hz h (by linarith only [hl, hd]) (by linarith only [hu, hd])
    2 (by decide) (by simpa using hn)
  exact a.full_input z (S.real_size_one j) c.positive hl hu
    ((lt_div_iff₀ (S.real_size_pos j)).mp hm).le

end Cerny.Scale.Routed
