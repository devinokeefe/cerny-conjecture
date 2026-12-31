module

public import Cerny.RowanSmall
public import Cerny.Effective.Vendor.B.RowanPhysical
public import Cerny.Effective.Vendor.B.RowanEnvelope

/-!
# Rowan (1)–(8). Exclusion of a small recovery set

The conclusion is uniform over all finite alphabets, all prices and
all selectors satisfying the displayed inequalities. The cutoff K is
allowed to depend on n.

Modified copy: `small_support` becomes `small_support_at`. The level count `t`,
the tolerance `τ` (with the two inequalities of `threshold`) and the size `n`
(with an `Envelope` at `routeR k t`) are arguments instead of existential
choices and a `∀ᶠ`.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Rowan

open Cerny Cerny.Rowan

open Stat

universe u

/-- Both the lower bound for any common recovery set and the large
branch of the support alternative hold for the same tolerance. -/
theorem small_support_at {k t n : ℕ} {β ξ τ : ℝ} (hk : 1 ≤ k) (hβ : 0 < β)
    (hτ : 0 < τ) (hsmall : (96*k+14:ℝ)*τ ≤ β/2)
    (htiny : (12+2*((t:ℝ)+1))*τ ≤ routeTau k t*β/2)
    (q : Envelope n k t β ξ τ (routeR k t)) :
      ∀ {ι : Type u} [Finite ι] {A : DFA ι (Fin n)}
        {Y : Finset (Fin n)} {G : Draw ι} {B d K : ℕ} {ρ p : ℝ} {a w : List ι},
        Setting A Y G B d ρ a w p k K β ξ τ →
        (∀ V, Recovery A Y V K → 10*τ*n < (V.card:ℝ)) ∧
        (∀ D, Universal A D K →
          ((Y \ possible Y (Null A D)).card : ℝ) ≤ 2 * (Y.card*ρ + 4*d)) := by
  obtain ⟨hτ₀, hroute⟩ := route_exclusion.{u} hk t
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

end Cerny.Effective.Rowan
