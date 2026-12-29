module

public import Cerny.FanSparseChart
public import Cerny.LocalInput

/-!
# Case B, Part 9. The extra terminal length bound

The same chart data are used as in the global case. The shorter
terminal word leaves room for every history in the local loss tests.
-/

@[expose] public section
noncomputable section

open Filter

namespace Cerny.Local

universe u

/-- B9. The local version of the joint seed estimate. -/
def HasSeed : Prop :=
  ∀ α β θ₀ : ℝ, 0 < α → 0 < β → 0 < θ₀ → θ₀ ≤ 1 / 100000 →
    ∃ e ξ : ℝ, 0 < e ∧ e ≤ θ₀ ∧ 0 < ξ ∧ ξ ≤ θ₀ / 32 ∧
      ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) (A : DFA ι (Fin n)) (η P U : ℝ) (w : List ι),
        η ≤ θ₀ → A.LocalInput α β η P U w →
        ∀ θ : ℝ, θ₀ ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
        ∃ (Ω : Type) (_ : Fintype Ω) (d : FiniteLaw Ω) (W : Ω → List ι),
          ∃ q : Chart.Seed A (A.fullImage w) d W α θ₀ θ e ξ (P / (n : ℝ)^2) ((n : ℝ)^η),
            P / (n:ℝ)^2 * q.terminal.ℓ.length ≤ U + P / (n:ℝ)^2 * w.length

end Cerny.Local
