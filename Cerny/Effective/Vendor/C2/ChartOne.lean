module

public import Cerny.Main

/-!
# The first chart at one size (modified copy of the S1 glue)

`Cerny.Scale.Common` and `Cerny.Scale.Routed` hold along a sequence, with the chart horizon
below `n^{2+ε}` for every `ε > 0` eventually and the plateau `(2, p)` coarse in the limit.
`ChartOne` is their content at one automaton: a chart point with `Good`, the route length, a
horizon below `n^{2+ε₀/4}`, and the coarse inequality at `p - ε₀/4`. From it, with
`80 ≤ n^{ε₀/4}`, follow the single-size forms of `Common.uniform_loss` (`band_of`),
`Common.uniform_cost` (`charged_of`), `Routed.access` (`access_of`), `Routed.cost`
(`cost_of`) and `Routed.full_input` (`full_input_of`), for every `ε ≥ ε₀` (bands for
`ε ≥ ε₀/2`).
-/

@[expose] public section

namespace Cerny.Effective.Scale

open Cerny Cerny.Scale Real

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {q : Point ι} {ρ p ε₀ : ℝ}

/-- The first chart at one size. -/
structure ChartOne (A : DFA ι (Fin n)) (q : Point ι) (ρ p ε₀ : ℝ) : Prop where
  positive : 0 < ρ
  good : q.Good A ρ
  route : 13 * Nat.clog 2 n * n ^ 2 ≤ q.T
  short : q.H ≤ powerBudget n (2 + ε₀ / 4)
  small : 64 * (A.rankR (q.s 0) - A.rankR (powerBudget n (p - ε₀ / 4))) ≤
    A.rankR (powerBudget n (p - ε₀ / 4)) / 2

namespace ChartOne

variable (c : ChartOne A q ρ p ε₀)
include c

theorem small_le (hn : 1 ≤ (n : ℝ)) {h : ℝ} (hh : h ≤ p - ε₀ / 4) :
    64 * (A.rankR (q.s 0) - A.rankR (powerBudget n h)) ≤ A.rankR (powerBudget n h) / 2 := by
  have := A.rankR_antitone (powerBudget_mono hn hh)
  linarith [c.small]

theorem short_le (hn : 1 ≤ (n : ℝ)) {h : ℝ} (hh : 2 + ε₀ / 4 ≤ h) : q.H ≤ powerBudget n h :=
  c.short.trans (powerBudget_mono hn hh)

/-- `Cerny.Scale.Common.uniform_loss` at one size. -/
theorem band_of (hn : 1 ≤ (n : ℝ)) (h80 : 80 ≤ (n : ℝ) ^ (ε₀ / 4)) (hε₀ : 0 < ε₀) :
    ∀ ε h : ℝ, ε₀ / 2 ≤ ε → 2 + ε ≤ h → h ≤ p - ε → q.Band A ρ p ε h := by
  intro ε h he hh hh'
  have h80' : 80 ≤ (n : ℝ) ^ (ε / 2) :=
    h80.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
  exact c.good.band hn (by linarith) h80' (c.short_le hn (by linarith))
    (c.small_le hn (by linarith)) hh hh'

/-- `Cerny.Scale.Common.uniform_cost` at one size, with multiplier `K`. -/
theorem charged_of (hn : 1 ≤ (n : ℝ)) (h80 : 80 ≤ (n : ℝ) ^ (ε₀ / 4)) (hε₀ : 0 < ε₀) :
    ∀ ε h : ℝ, ε₀ ≤ ε → 2 + ε ≤ h → h ≤ p - ε →
      ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ (n : ℝ) ^ (ε / 2) → q.Charged A ρ p ε h K := by
  intro ε h he hh hh' K hk hk'
  have hpos : (0 : ℝ) < n := by linarith
  have hl := c.band_of hn h80 hε₀ ε h (by linarith) hh hh'
  have hext := c.band_of hn h80 hε₀ (ε / 2) (h + ε / 2) (by linarith) (by linarith)
    (by linarith)
  have hb := c.short_le hn (show 2 + ε₀ / 4 ≤ 2 + ε / 2 by linarith)
  have htwo : ((2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
    have : (80 : ℝ) ≤ (n : ℝ) ^ (ε / 2) :=
      h80.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
    norm_num; linarith
  refine ⟨hl, hk, hb, ?_, ?_⟩
  · apply (Nat.mul_le_mul_left 2 (hl.short.trans hb)).trans
    exact (Point.budget_mul hpos htwo _).trans (powerBudget_mono hn (by linarith))
  · have hcap := hext.upper
    rw [show 1 + (h + ε / 2) - p + ε / 2 = 1 + h - p + ε by ring] at hcap
    exact le_trans (Nat.cast_le.mpr (A.activeLoss_monotone _
      (Point.budget_mul hpos hk' h))) hcap

/-- `Cerny.Scale.Routed.access` at one size. -/
theorem access_of (hc : A.StronglyConnected) (hn : 2 ≤ n) :
    ∃ (Ω : Type) (_ : Fintype Ω) (d : FiniteLaw Ω) (W : Ω → List ι), Access q A d W := by
  obtain ⟨Ω, hΩ, d, W, hw, hm⟩ := Scale.route_mixer hc hn
  refine ⟨Ω, hΩ, d, W, fun i => (hw i).trans c.route, hm, ?_⟩
  intro i
  rw [List.length_append, two_mul]
  exact Nat.add_le_add ((hw i).trans c.route) c.good.select.short

/-- `Cerny.Scale.Routed.cost` at one size. -/
theorem cost_of (hn : 1 ≤ (n : ℝ)) {η : ℝ} (hη : ε₀ / 2 ≤ η) (h2 : 2 ≤ (n : ℝ) ^ (η / 2)) :
    2 * q.T ≤ powerBudget n (2 + η) := by
  have htwo : ((2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (η / 2) := by simpa using h2
  refine (Nat.mul_le_mul_left 2 (c.good.short.trans
    (c.short_le hn (h := 2 + η / 2) (by linarith)))).trans ?_
  exact (Point.budget_mul (by linarith) htwo _).trans (powerBudget_mono hn (by linarith))

/-- `Cerny.Scale.Routed.full_input` at one size: one access law serves every `h` with
`2 + 2δ ≤ h`, `h + 2δ ≤ p`. -/
theorem full_input_of (hc : A.StronglyConnected) (hn2 : 2 ≤ n)
    (h80 : 80 ≤ (n : ℝ) ^ (ε₀ / 4)) (hε₀ : 0 < ε₀) {α δ : ℝ} (hδ : ε₀ ≤ δ)
    (hd : α * n ≤ (A.rank q.B : ℝ)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (pl : FiniteLaw Ω) (W : Ω → List ι),
      ∀ h : ℝ, 2 + 2 * δ ≤ h → h + 2 * δ ≤ p →
        FullInput A q.B (powerBudget n h) (2 * q.T) (A.activeLoss q.B (2 * powerBudget n h))
          (A.activeLoss q.B q.T) α δ pl W := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨Ω, hΩ, pl, W, a⟩ := c.access_of hc hn2
  refine ⟨Ω, hΩ, pl, W, fun h hl hu => ?_⟩
  have h2 : ((2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
    have : (80 : ℝ) ≤ (n : ℝ) ^ (δ / 2) :=
      h80.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
    norm_num; linarith
  have z := c.charged_of hn h80 hε₀ δ h hδ (by linarith) (by linarith) 2 (by decide) h2
  exact a.full_input z hn c.positive hl hu hd

end ChartOne

end Cerny.Effective.Scale
