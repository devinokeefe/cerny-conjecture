module

public import Cerny.PhaseIntegrated
public import Cerny.PhaseScaleGap
public import Cerny.PhaseScalePrior
public import Cerny.SelectorSelect

/-!
# B.4. Finite growth bound from terminal price comparisons
-/

@[expose] public section

namespace Cerny.Phase.Scales.Sizes

open Lists

variable {α : Type*} {n : ℕ} {A : DFA α (Fin n)} {β θ r R P E : ℝ}
    {d c w : List α} {price : ℕ → ℝ}

/-- B.4.56. End of the finite argument for any terminal price function
satisfying the prior bound and the two private-test comparisons. -/
theorem count_of_tests (h : Sizes n r R) (hr : r = (n : ℝ) ^ (θ / 200))
    (hR : R = (n : ℝ) ^ (θ / 8)) (hθ : 0 ≤ θ)
    (hp : 1 ≤ P) (hp' : P ≤ r) (he : 1 ≤ E) (he' : E ≤ r)
    (hn : (n : ℝ) ≤ r * A.rank w) (S : A.PrivateSelector β θ)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hd : A.CompressionWord (A.fullImage w) θ 32 d)
    (hd' : A.CompressionWord (A.fullImage w) θ 180 c)
    (hprot : A.Protected (A.fullImage w) (horizon n R))
    (hw : 1 + P / (n : ℝ) ^ 2 * w.length ≤ E)
    (hprior : PriorEstimate (record A w (path n R) price E (shift n R))
      (priorBudget n (A.rank w) (priorLevels r) E (tolerance n) (slopeCost n r R)))
    (hfloor : ∀ l : ℕ, P / (n : ℝ) ^ 2 * l ≤ price l)
    (h₁ : ∀ g : Datum A (Origins A w) price E (shift n R),
      LossThrough A w (P / (n : ℝ) ^ 2) (g.terminal.length + 2 * limit n θ))
    (h₂ : LossThrough A w (P / (n : ℝ) ^ 2) (w.length + 2 * limit n θ)) :
    A.LowGrowthAt θ := by
  obtain ⟨L, U, hu, hJ, hM, hN⟩ := h.select hr hR hθ hp hp' he he' hn S hc hs hd hd' hprot
  have hR₀ := h.Rpos
  have hterm := L.terminal
  have hall := L.allSlots
  have hx : reserve n R + slots R * (3 * letters n R 160) + path n R ≤ limit n θ := by
    rw [← horizon_eq h.npos hR]
    omega
  have hpriv := S.privateAB.mono hx
  have hleft : reserve n R + slots R * (3 * letters n R 160) ≤ horizon n R := by omega
  have hgap : 4 * R ^ 168 * U.energy * (1 + R ^ 72) < sensitivity R ^ 2 := by
    rw [Budget.energy, hN, hM]
    exact h.gap
  unfold DFA.LowGrowthAt
  rw [← letters_eq h.npos hR]
  apply h.final_gain hR
  exact integrated_count (k := cuts R) S.tests U hu hw (by rw [hJ]; exact L.twice)
    L.command hall (h.rank_many hn) (hprot.mono hleft) (hprot.mono L.plusD) hpriv
    (by positivity) (by unfold sensitivity; positivity) hgap h.menu_bound h.slot_card h.mark_slot
    (by linarith [h.Rbig] : 200 ≤ R) h.mark_le (Nat.le_ceil _) h.log_bound
    (h.prior_le (zero_le_one.trans he) he' hn) (h.discrepancy he') h.fit
    (h.noise_small.trans_lt (by norm_num)) shift_small hprior hfloor h₁ h₂

end Cerny.Phase.Scales.Sizes
