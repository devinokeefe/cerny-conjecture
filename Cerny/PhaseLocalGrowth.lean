module

public import Cerny.PhaseLocalCharge

/-!
# B.4. Local growth bound under bounded append loss

The terminal tests require comparisons only through the original
length plus three copies of the horizon. One copy accommodates the
terminal barrier. The remaining two cover the test preparations.
-/

@[expose] public section

namespace Cerny.Phase.Scales.Sizes

open Lists

variable {α : Type*} {n : ℕ} {A : DFA α (Fin n)} {β θ r R P : ℝ}
    {d c w : List α}

theorem local_protection (h : Sizes n r R) (hp : 0 ≤ P) (hp' : P ≤ r)
    (hloss : LossThrough A w (P / (n : ℝ) ^ 2) (w.length + 3 * horizon n R)) :
    A.Protected (A.fullImage w) (horizon n R) := by
  apply A.protected_of_no_loss
  intro v hv
  have h₀ := hloss v (by omega)
  have h₁ := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv)
    (div_nonneg hp (sq_nonneg (n : ℝ)))).trans_lt (h.price_small hp hp')
  by_contra! hlt
  have h₂ : A.rank (w ++ v) + 1 ≤ A.rank w := hlt
  have h₃ : (A.rank (w ++ v) : ℝ) + 1 ≤ A.rank w := by exact_mod_cast h₂
  unfold DFA.rank at h₀ h₃
  rw [DFA.fullImage_append] at h₃
  linarith only [h₀, h₁, h₃]

/-- B.4.62. Local analogue of priced_growth. It requires no minimizer
beyond the displayed comparison horizon. -/
theorem local_growth [Fintype α] (h : Sizes n r R) (hr : r = (n : ℝ) ^ (θ / 200))
    (hR : R = (n : ℝ) ^ (θ / 8)) (hθ : 0 ≤ θ)
    (hp : 1 ≤ P) (hp' : P ≤ r) (he' : 2 + P / (n : ℝ) ^ 2 * w.length ≤ r)
    (hn : (n : ℝ) ≤ r * A.rank w) (S : A.PrivateSelector β θ)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hd : A.CompressionWord (A.fullImage w) θ 32 d)
    (hd' : A.CompressionWord (A.fullImage w) θ 180 c)
    (hloss : LossThrough A w (P / (n : ℝ) ^ 2) (w.length + 3 * horizon n R)) :
    A.LowGrowthAt θ := by
  let p := P / (n : ℝ) ^ 2
  let price := localPrice p r w.length (horizon n R)
  have hP := zero_le_one.trans hp
  have hp₀ : 0 ≤ p := div_nonneg hP (sq_nonneg _)
  have hprot := h.local_protection hP hp' hloss
  have hb := h.local_bounds hP hp' hloss
  have he : 1 ≤ 1 + price w.length := le_add_of_nonneg_right (hb.nonneg _)
  have hcost : 1 + price w.length ≤ r := by
    have h₀ : price w.length ≤ P / (n : ℝ) ^ 2 * w.length + 1 :=
      localPrice_short h.rpos.le h.horizon_pos le_rfl
    linarith
  have hsmall : 21 * (1 + price w.length) ^ 2 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (h.cost_bad he hcost (le_mul_of_one_le_left h.npos.le h.r1)).trans_lt
      (by linarith [h.npos])
  refine h.count_of_comparisons hr hR hθ hp hp' hcost hn S hc hs hd hd' hprot hb
    (h.local_charges hP hp') localPrice_floor ?_ ?_
  · intro g
    have ht := local_terminal_length g hp₀ (by simpa only [Fintype.card_fin] using h.log)
      h.horizon_pos hsmall
    have ht' : g.terminal.length < w.length + horizon n R := by exact_mod_cast ht
    rw [← horizon_eq h.npos hR]
    exact fun v hv => hloss v (by omega)
  · rw [← horizon_eq h.npos hR]
    exact fun v hv => hloss v (by omega)

end Cerny.Phase.Scales.Sizes
