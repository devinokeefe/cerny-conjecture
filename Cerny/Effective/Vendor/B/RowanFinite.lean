module

public import Cerny.RowanObserve
public import Cerny.RowanMinor
public import Cerny.Effective.Vendor.B.RowanIterate

/-!
# Rowan (1)–(8). Finite exclusion

A fixed number m of levels suffices whenever the cap n² is below r^m.
The constants τ and R₀ quantify the allowed fraction of exceptions
and the required growth factor.

Modified copy: `τ` and `R₀` are named by `finiteTau` and `finiteR`.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Rowan

open Cerny Cerny.Rowan

open Stat Finset

universe u

/-- The tolerated fraction of exceptions of `finite_exclusion`. -/
def finiteTau (k : ℕ) (c : ℝ) (m : ℕ) : ℝ :=
  min (1/16) (Trial.iterTau (2*(k:ℝ)) c (tolerance k) m / (2*k+1))

/-- The required growth factor of `finite_exclusion`. -/
def finiteR (k : ℕ) (c : ℝ) (m : ℕ) : ℝ := Trial.iterR (2*(k:ℝ)) c (tolerance k) m

/-- Uniformly in every readout parameter not displayed in k,c,
mixing error at most n⁻⁴ suffices. -/
theorem finite_exclusion {k : ℕ} {c : ℝ} (hk : 1 ≤ k) (hc : 0 < c) (m : ℕ) :
    0 < finiteTau k c m ∧
    ∀ {n C L K : ℕ} {ι : Type u} [Finite ι] {A : DFA ι (Fin n)}
      {Y U V T : Finset (Fin n)} {p : Fin n → ℝ} {G F : Draw ι}
      {w : List ι} {α b price σ R D ρ W r : ℝ},
      A.StronglyConnected → A.Synchronizing →
      Readout A Y V p G w T C L k K α b price σ R →
      Floor A Y U F p C c D ρ →
      Limits n L α R r → Prices n C L price σ r →
      ∀ a : List ι, A.fullImage a ⊆ Y →
        (∀ t : List ι, t.length ≤ L → (↑(Y.card - (A.act Y (t ++ a)).card) : ℝ) ≤ W) →
        0 ≤ ρ → ρ * (n:ℝ)^4 ≤ 1 →
        2*W + V.card + D ≤ finiteTau k c m * Y.card → finiteR k c m ≤ r →
        r^m ≤ (n:ℝ)^2 := by
  have hk' : 0 < k := hk
  have hB : 0 < 2*(k:ℝ) := by positivity
  obtain ⟨hτ, h⟩ := Trial.bound.{u} hB hc (tolerance_pos hk) m
  set τ := Trial.iterTau (2*(k:ℝ)) c (tolerance k) m
  let ε := min (1/16) (τ/(2*k+1))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨he, ?_⟩
  intro n C L K ι hι A Y U V T p G F w α b price σ R D ρ W r hconn hs z f q hz
    a ha hW hρ hsmall hrare hlarge
  change 2*W + V.card + D ≤ ε * Y.card at hrare
  have hw : 0 ≤ W := (Nat.cast_nonneg _).trans (hW [] (by simp))
  have hl : D ≤ ε * Y.card := by
    linarith only [hrare, hw, Nat.cast_nonneg (α := ℝ) V.card]
  have hm := (q.motion f.nonempty hρ hsmall he.le hl hB.le).trans
    ((le_div_iff₀ (by positivity : 0 < 2*(k:ℝ)+1)).mp
      (show ε ≤ τ/(2*k+1) from min_le_right _ _))
  have hv := q.rare f.nonempty hρ hsmall
    (show ε ≤ 1/16 from min_le_left _ _) hrare
  let ht := z.trial f hconn hs q hz a ha hW hρ (q.drift hρ hsmall) hv
  rw [← Nat.cast_pow]
  exact h ht hm hlarge

end Cerny.Effective.Rowan
