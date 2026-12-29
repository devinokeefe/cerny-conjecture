module

public import Cerny.PhaseScaleCount

/-!
# B.4. Growth bound for a price minimizer
-/

@[expose] public section

namespace Cerny.Phase.Scales.Sizes

open Lists

variable {α : Type*} [Fintype α] {n : ℕ} {A : DFA α (Fin n)} {β θ r R P : ℝ}
    {d c w : List α} {price : ℕ → ℝ}

/-- B.4.57. Reserve a shift and choose the prior bound using only the
two rank comparisons in RankBounds. -/
theorem count_of_comparisons (h : Sizes n r R) (hr : r = (n : ℝ) ^ (θ / 200))
    (hR : R = (n : ℝ) ^ (θ / 8)) (hθ : 0 ≤ θ)
    (hp : 1 ≤ P) (hp' : P ≤ r) (he' : 1 + price w.length ≤ r)
    (hn : (n : ℝ) ≤ r * A.rank w) (S : A.PrivateSelector β θ)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hd : A.CompressionWord (A.fullImage w) θ 32 d)
    (hd' : A.CompressionWord (A.fullImage w) θ 180 c)
    (hprot : A.Protected (A.fullImage w) (horizon n R))
    (hcomp : RankBounds A w (path n R) price)
    (hcost : Charges n price (slopeCost n r R))
    (hfloor : ∀ l : ℕ, P / (n : ℝ) ^ 2 * l ≤ price l)
    (h₁ : ∀ g : Datum A (Origins A w) price (1 + price w.length) (shift n R),
      LossThrough A w (P / (n : ℝ) ^ 2) (g.terminal.length + 2 * limit n θ))
    (h₂ : LossThrough A w (P / (n : ℝ) ^ 2) (w.length + 2 * limit n θ)) :
    A.LowGrowthAt θ := by
  have he := le_add_of_nonneg_right (a := (1 : ℝ)) (hcomp.nonneg w.length)
  have hb := h.law (zero_le_one.trans he) he'
  refine h.count_of_tests hr hR hθ hp hp' he he' hn S hc hs hd hd' hprot
    (add_le_add le_rfl (hfloor _)) ?_ hfloor h₁ h₂
  have hb' : LawBudget (Fintype.card (Fin n)) (priorLevels r) (shift n R)
      (1 + price w.length) (tolerance n) (slopeCost n r R) := by
    simpa only [Fintype.card_fin] using hb
  have hc' : Charges (Fintype.card (Fin n)) price (slopeCost n r R) := by
    simpa only [Fintype.card_fin] using hcost
  simpa only [Fintype.card_fin] using terminal_prior hcomp hb' hc'

/-- B.4.58. Global price minimizers give every comparison needed for
the terminal prior, common compression and both private tests. -/
theorem priced_growth (h : Sizes n r R) (hr : r = (n : ℝ) ^ (θ / 200))
    (hR : R = (n : ℝ) ^ (θ / 8)) (hθ : 0 ≤ θ)
    (hp : 1 ≤ P) (hp' : P ≤ r) (he' : 1 + P / (n : ℝ) ^ 2 * w.length ≤ r)
    (hn : (n : ℝ) ≤ r * A.rank w) (S : A.PrivateSelector β θ)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hd : A.CompressionWord (A.fullImage w) θ 32 d)
    (hd' : A.CompressionWord (A.fullImage w) θ 180 c)
    (hw : A.PriceMinimizer (P / (n : ℝ) ^ 2) w) :
    A.LowGrowthAt θ := by
  have hp₀ : 0 ≤ P / (n : ℝ) ^ 2 := div_nonneg (zero_le_one.trans hp) (sq_nonneg _)
  have hsm := h.price_small (zero_le_one.trans hp) hp'
  have hprot := hw.protected_image hp₀ hsm
  have hL : P / (n : ℝ) ^ 2 * path n R ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr path_short) hp₀).trans hsm.le
  exact h.count_of_comparisons (price := fun l => P / (n : ℝ) ^ 2 * l)
    hr hR hθ hp hp' he' hn S hc hs hd hd' hprot (price_rank_bounds hw hp₀ hL)
    (charges_linear hp₀ (by linarith [h.cost_small]) (h.price_rate hp'))
    (fun _ => le_rfl) (fun _ v _ => hw.loss_image v) (fun v _ => hw.loss_image v)

end Cerny.Phase.Scales.Sizes
