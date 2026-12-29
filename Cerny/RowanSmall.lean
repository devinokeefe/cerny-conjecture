module

public import Cerny.RowanSetting

/-!
# Rowan (1)–(8). Exclusion of a small recovery set

The conclusion is uniform over all finite alphabets, all prices and
all selectors satisfying the displayed inequalities. The cutoff K is
allowed to depend on n.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Stat Filter

universe u

theorem threshold {k t : ℕ} {β τ₀ : ℝ} (hβ : 0 < β) (hτ₀ : 0 < τ₀) :
    ∃ τ : ℝ, 0 < τ ∧ (96*k+14:ℝ)*τ ≤ β/2 ∧
      (12+2*((t:ℝ)+1))*τ ≤ τ₀*β/2 := by
  refine ⟨min (β/2 / (96*k+14)) (τ₀*β/2 / (12+2*((t:ℝ)+1))), by positivity, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

/-- Both the lower bound for any common recovery set and the large
branch of the support alternative hold for the same tolerance. -/
theorem small_support {k : ℕ} {β ξ : ℝ} (hk : 1 ≤ k)
    (hβ : 0 < β) (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {ι : Type u} [Finite ι] {A : DFA ι (Fin n)}
        {Y : Finset (Fin n)} {G : Draw ι} {B d K : ℕ} {ρ p : ℝ} {a w : List ι},
        Setting A Y G B d ρ a w p k K β ξ τ →
        (∀ V, Recovery A Y V K → 10*τ*n < (V.card:ℝ)) ∧
        (∀ D, Universal A D K →
          ((Y \ possible Y (Null A D)).card : ℝ) ≤ 2 * (Y.card*ρ + 4*d)) := by
  obtain ⟨t, ht⟩ := exists_nat_gt (2 / ξ)
  have ht' : 2 < ξ*t := by
    rw [mul_comm]
    exact (div_lt_iff₀ hξ).mp ht
  obtain ⟨τ₀, R₀, hτ₀, hroute⟩ := route_exclusion.{u} hk t
  obtain ⟨τ, hτ, hsmall, htiny⟩ := threshold (t := t) (k := k) hβ hτ₀
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [eventually_envelope hβ hξ hξ' ht' k τ R₀] with n q
  intro ι hι A Y G B d K ρ p a w z
  obtain ⟨hd, hρ⟩ := z.losses q hτ
  have lower (V : Finset (Fin n)) (h : Recovery A Y V K) : 10*τ*n < (V.card:ℝ) := by
    have he := hroute z.connected z.sync z.route h z.positive (by positivity : 0 < β/4)
      z.ratio z.slope z.price (z.margin q hτ hsmall) q.limits q.large z.deficit z.mix
      z.block (q.display z.slope z.display) q.power q.constant q.growth a z.chart z.returns
    exact excess_exception hτ₀ htiny (z.chart_size hβ hk) le_rfl hd he
  refine ⟨lower, ?_⟩
  intro D hD
  refine (z.route.null_alternative D).resolve_left ?_
  have hl := lower _ (hD.recovery Y)
  intro hm
  linarith only [hl, hm, hd, hρ]

end Cerny.Rowan
