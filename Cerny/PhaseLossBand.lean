module

public import Cerny.PhaseLossEstimate

/-!
# S1. Power bounds uniform on every closed interior interval
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale.Point

variable {ι : Type*} {n : ℕ} {q : Point ι} {A : DFA ι (Fin n)}
    {ρ p h ε : ℝ}

/-- The loss is the actual maximum through twice the test horizon
among returns ending in the chart word. -/
structure Band (q : Point ι) (A : DFA ι (Fin n)) (ρ p ε h : ℝ) : Prop extends q.Good A ρ where
  fits : q.H ≤ powerBudget n h
  lower : (n:ℝ) ^ (h - 2 + ρ - ε) ≤ A.activeLoss q.B (powerBudget n h)
  upper : (A.activeLoss q.B (powerBudget n h) : ℝ) ≤ (n:ℝ) ^ (1 + h - p + ε)
  reference : A.rankR q.T - A.rankR q.H ≤
    (n:ℝ) ^ (2 + ε - h) * A.activeLoss q.B (powerBudget n h)

namespace Good

variable (g : q.Good A ρ)

include g

theorem reference_power (hn : 1 ≤ (n:ℝ)) (he : 80 ≤ (n:ℝ) ^ (ε / 2))
    (hb : q.H ≤ powerBudget n (2 + ε / 2)) (hh : 2 + ε / 2 ≤ h) (hh' : 0 ≤ h)
    (hs : 64 * (A.rankR (q.s 0) - A.rankR (powerBudget n h)) ≤
      A.rankR (powerBudget n h) / 2) :
    A.rankR q.T - A.rankR q.H ≤
      (n:ℝ) ^ (2 + ε - h) * A.activeLoss q.B (powerBudget n h) := by
  have hn₀ := zero_lt_one.trans_le hn
  have href := A.reference_loss g.select g.short hb
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn₀ h)
  apply (mul_le_mul_of_nonneg_right href (by positivity)).trans
  apply (g.compare_real hn hb hh hh' hs).trans
  let d := (A.activeLoss q.B (powerBudget n h) : ℝ)
  calc
    _ ≤ (n:ℝ) ^ (ε / 2) * d * (n:ℝ) ^ (2 + ε / 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
    _ = _ := by
      rw [mul_right_comm _ d, ← Real.rpow_add hn₀,
        mul_right_comm _ (A.activeLoss q.B (powerBudget n h) : ℝ), ← Real.rpow_add hn₀]
      congr 2
      ring

theorem terminal_power (hn : 1 ≤ (n:ℝ)) (he : 80 ≤ (n:ℝ) ^ (ε / 2))
    (hb : q.H ≤ powerBudget n h) (hh : h ≤ p - ε / 2) (hh' : 0 ≤ p - ε / 2)
    (hs : 64 * (A.rankR (q.s 0) - A.rankR (powerBudget n (p - ε / 2))) ≤
      A.rankR (powerBudget n (p - ε / 2)) / 2) :
    (A.activeLoss q.B (powerBudget n h) : ℝ) ≤ (n:ℝ) ^ (1 + h - p + ε) := by
  have hn₀ := zero_lt_one.trans_le hn
  have hmax : (A.activeLoss q.B (powerBudget n (p - ε / 2)) : ℝ) ≤ n := by
    apply Nat.cast_le.mpr
    exact (A.activeLoss_le _ _).trans ((A.rank_le_card _).trans_eq (Fintype.card_fin n))
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn₀ (p - ε / 2))
  apply (g.compare_real hn hb hh hh' hs).trans
  calc
    _ ≤ (n:ℝ) ^ (ε / 2) * (n:ℝ) * (n:ℝ) ^ h := by gcongr
    _ = _ := by
      calc
        _ = (n:ℝ) ^ (ε / 2) * (n:ℝ) ^ (1:ℝ) * (n:ℝ) ^ h := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
          congr 1
          ring

/-- S1.17. A common pair of endpoint checks suffices for every h in the band. -/
theorem band (hn : 1 ≤ (n:ℝ)) (he₀ : 0 < ε) (he : 80 ≤ (n:ℝ) ^ (ε / 2))
    (hb : q.H ≤ powerBudget n (2 + ε / 2))
    (hs : 64 * (A.rankR (q.s 0) - A.rankR (powerBudget n (p - ε / 2))) ≤
      A.rankR (powerBudget n (p - ε / 2)) / 2)
    (hh : 2 + ε ≤ h) (hh' : h ≤ p - ε) :
    q.Band A ρ p ε h := by
  have hx : 2 + ε / 2 ≤ h := by linarith
  have hy : h ≤ p - ε / 2 := by linarith
  have hsmall := A.rankR_antitone (powerBudget_mono hn hy)
  have hf := hb.trans (powerBudget_mono hn hx)
  have href := g.reference_power hn he hb hx (by linarith) (by linarith only [hsmall, hs])
  refine ⟨g, hf, ?_, g.terminal_power hn he hf hy (by linarith) hs, href⟩
  have hn₀ := zero_lt_one.trans_le hn
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hn₀ (2 + ε - h))
  rw [← Real.rpow_add hn₀, show 2 + ε - h + (h - 2 + ρ - ε) = ρ by ring]
  exact g.gain.trans href

end Good

end Cerny.Scale.Point
