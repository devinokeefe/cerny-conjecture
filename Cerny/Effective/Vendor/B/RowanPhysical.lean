module

public import Cerny.RowanRoute
public import Cerny.Effective.Vendor.B.RowanFinite

/-!
# Rowan (1)–(8). Finite lower bound for the exception set

This form permits recovery through arbitrary terminal tests.
It uses no support alternative.

Modified copy: `τ` and `R₀` are named by `routeTau` and `routeR`.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Rowan

open Cerny Cerny.Rowan

open Stat

universe u

/-- The tolerance of `route_exclusion`. -/
def routeTau (k t : ℕ) : ℝ := finiteTau k (1 / (2:ℝ)^(t+1)) t

/-- The required growth factor of `route_exclusion`. -/
def routeR (k t : ℕ) : ℝ := finiteR k (1 / (2:ℝ)^(t+1)) t

theorem route_exclusion {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    0 < routeTau k t ∧
    ∀ {n B d L K : ℕ} {ι : Type u} [Finite ι] {A : DFA ι (Fin n)}
      {Y V : Finset (Fin n)} {G : Draw ι} {w : List ι} {α p ρ W r : ℝ},
      A.StronglyConnected → A.Synchronizing →
      Route A Y G B d ρ → Recovery A Y V K →
      0 < K → 0 < α →
      |(Y.card : ℝ)/A.rank w - (k:ℝ)| ≤ 1/10 →
      0 ≤ p →
      (∀ v, (A.rank w : ℝ) - (A.act (A.fullImage w) v).card ≤ p * v.length) →
      Margin n B L k K α p (n * ρ) w (A.rank w) →
      Limits n L α (32*k) r →
      (k+2 : ℝ) * (t+1) ≤ r → d*r ≤ Y.card → ρ * (n:ℝ)^4 ≤ 1 →
      p * B * r^9 ≤ 1 → p * L * (k+2 : ℝ) ≤ 1 →
      (n:ℝ)^2 < r^t → multiplier t ^ t ≤ n → routeR k t ≤ r →
      ∀ a : List ι, A.fullImage a ⊆ Y →
        (∀ v : List ι, v.length ≤ L → (↑(Y.card - (A.act Y (v ++ a)).card) : ℝ) ≤ W) →
        routeTau k t * Y.card < 2 * W + V.card + 2 * (((t+1)*d : ℕ) : ℝ) := by
  have hc : 0 < 1 / (2:ℝ)^(t+1) := by positivity
  obtain ⟨hτ, hx⟩ := finite_exclusion.{u} hk hc t
  refine ⟨hτ, ?_⟩
  intro n B d L K ι hι A Y V G w α p ρ W r hconn hs g hrec hK hα hb hp
    hprice hmargin q hbig hd hρ hB hL hpow hconst hr a ha hW
  have hr' := q.pos
  have hmix := (mul_le_mul_of_nonneg_left q.states g.nonneg).trans (q.small_mix g.nonneg hρ).1
  obtain ⟨hc', hcap⟩ := route_blocks g.positive hr' hd hmix hpow hconst
  obtain ⟨U, F, p', w', T, f, z⟩ := g.observation
    (div_nonneg (multiplier_pos t).le hr'.le) hc' hcap hK hk hp hα rfl hb
    hprice hmargin hrec
  have h := route_prices hk q hbig g.nonneg hρ hb hp hB hL
  exact lt_of_not_ge fun he => hpow.not_ge
    (hx hconn hs z f q h a ha hW g.nonneg hρ he hr)

end Cerny.Effective.Rowan
