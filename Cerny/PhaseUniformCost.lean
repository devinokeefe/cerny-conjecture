module

public import Cerny.PhaseUniform

/-!
# S1. Cost controls through fixed multiples of physical time
-/

@[expose] public section

open Filter

namespace Cerny.Scale.Point

variable {ι : Type*} {n : ℕ} {q : Point ι} {A : DFA ι (Fin n)}
    {ρ p h ε : ℝ} {K : ℕ}

/-- Use d = activeLoss B (K H). This includes all unclosed tests
through K H and all tests ending in B through twice that length. -/
structure Charged (q : Point ι) (A : DFA ι (Fin n)) (ρ p ε h : ℝ) (K : ℕ) : Prop
    extends q.Band A ρ p ε h where
  multiplier : 1 ≤ K
  short_time : q.H ≤ powerBudget n (2 + ε / 2)
  room_time : 2 * q.T ≤ powerBudget n h
  cap : (A.activeLoss q.B (K * powerBudget n h) : ℝ) ≤ (n:ℝ) ^ (1 + h - p + ε)

theorem budget_mul {k : ℝ} (hn : 0 < (n:ℝ)) (hk : (K:ℝ) ≤ (n:ℝ) ^ k) (h : ℝ) :
    K * powerBudget n h ≤ powerBudget n (h + k) := by
  apply Nat.le_floor
  rw [Nat.cast_mul, Real.rpow_add hn, mul_comm (K:ℝ)]
  exact mul_le_mul (powerBudget_le _) hk (Nat.cast_nonneg _) (by positivity)

namespace Charged

variable (b : q.Charged A ρ p ε h K)

include b

theorem monotone_loss : (A.activeLoss q.B (powerBudget n h) : ℝ) ≤
    A.activeLoss q.B (K * powerBudget n h) :=
  Nat.cast_le.mpr (A.activeLoss_monotone _ (Nat.le_mul_of_pos_left _ b.multiplier))

theorem floor_loss :
    (n:ℝ) ^ (h - 2 + ρ - ε) ≤ A.activeLoss q.B (K * powerBudget n h) :=
  b.lower.trans b.monotone_loss

theorem test {v : List ι} (hv : v.length ≤ K * powerBudget n h) :
    A.rank q.B - (A.act (A.fullImage q.B) v).card ≤
      A.activeLoss q.B (K * powerBudget n h) := by
  exact A.loss_le_activeLoss ((b.toGood.duration.trans b.fits).trans
    (Nat.le_mul_of_pos_left _ b.multiplier)) hv

theorem mixer_ratio :
    10 * (A.activeLoss q.B q.T : ℝ) ≤
      (n:ℝ) ^ (2 + ε - h) * A.activeLoss q.B (K * powerBudget n h) :=
  b.toBand.mixer.trans (mul_le_mul_of_nonneg_left b.monotone_loss (by positivity))

theorem mixer_word {v : List ι} (hv : v.length ≤ q.T) :
    10 * ((A.rank q.B : ℝ) - (A.act (A.fullImage q.B) (v ++ q.B)).card) ≤
      (n:ℝ) ^ (2 + ε - h) * A.activeLoss q.B (K * powerBudget n h) :=
  (b.toBand.return_bound hv).trans (mul_le_mul_of_nonneg_left b.monotone_loss (by positivity))

end Charged

end Cerny.Scale.Point

namespace Cerny.Scale.Common

universe u

variable {S : Sequence.{u}} {D : S.ProfileDrop} {q : (j : ℕ) → Point (S.Letter j)}
    {ρ : ℝ} (c : Common D q ρ)

include c

/-- S1.21. Use K = 2 for every physical word through twice the observation
horizon. The same conclusion holds simultaneously for all multipliers
through n^(ε/2). -/
theorem uniform_cost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ h : ℝ, 2 + ε ≤ h → h ≤ D.p - ε →
      ∀ K : ℕ, 1 ≤ K → (K:ℝ) ≤ (S.n j:ℝ) ^ (ε / 2) →
        (q j).Charged (S.A j) ρ D.p ε h K := by
  have ht : Tendsto (fun j => (S.n j:ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos he)).comp S.size_tendsto
  filter_upwards [c.uniform_loss he, c.uniform_loss (half_pos he),
    c.short (2 + ε / 2) (by linarith), ht.eventually (eventually_ge_atTop 2)]
    with j hs hs' hb htwo
  intro h hh hh' K hk hk'
  have hl := hs h hh hh'
  have hext := hs' (h + ε / 2) (by linarith) (by linarith)
  refine ⟨hl, hk, hb, ?_, ?_⟩
  · apply (Nat.mul_le_mul_left 2 (hl.short.trans hb)).trans
    have hh₂ : ((2:ℕ):ℝ) ≤ (S.n j:ℝ) ^ (ε / 2) := by simpa using htwo
    exact (Point.budget_mul (S.real_size_pos j) hh₂ _).trans
      (powerBudget_mono (S.real_size_one j) (by linarith))
  · have hcap := hext.upper
    rw [show 1 + (h + ε / 2) - D.p + ε / 2 = 1 + h - D.p + ε by ring] at hcap
    exact le_trans (Nat.cast_le.mpr ((S.A j).activeLoss_monotone _
      (Point.budget_mul (S.real_size_pos j) hk' h))) hcap

end Cerny.Scale.Common
