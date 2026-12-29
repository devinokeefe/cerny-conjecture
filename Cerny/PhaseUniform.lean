module

public import Cerny.PhaseLossBand

/-!
# S1. Uniform bounds for the chart, the return mixer and physical words
-/

@[expose] public section

open Filter

namespace DFA

variable {ι σ : Type*} [Fintype σ] [DecidableEq σ] (A : DFA ι σ)
    {B v : List ι} {H : ℕ}

/-- S1.18. Return loss also controls each unclosed word through H. -/
theorem loss_le_activeLoss (hb : B.length ≤ H) (hv : v.length ≤ H) :
    A.rank B - (A.act (A.fullImage B) v).card ≤ A.activeLoss B H := by
  have hh : (v ++ B).length ≤ 2 * H := by rw [List.length_append]; omega
  apply le_trans _ (A.le_activeLoss hh)
  rw [act_append]
  exact Nat.sub_le_sub_left (A.card_act_le _ _) _

end DFA

namespace Cerny.Scale.Point.Band

variable {ι : Type*} {n : ℕ} {q : Point ι} {A : DFA ι (Fin n)}
    {ρ p ε h : ℝ} (b : q.Band A ρ p ε h)

include b

/-- S1.19. A return of total length 2T uses a rank comparison
through 3T including the initial chart word. -/
theorem mixer :
    10 * (A.activeLoss q.B q.T : ℝ) ≤
      (n:ℝ) ^ (2 + ε - h) * A.activeLoss q.B (powerBudget n h) := by
  have hu := A.activeLoss_upper b.select.short
  rw [b.select.optimal] at hu
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 10)).trans
    (b.toGood.early.trans b.reference)

theorem return_bound {v : List ι} (hv : v.length ≤ q.T) :
    10 * ((A.rank q.B : ℝ) - (A.act (A.fullImage q.B) (v ++ q.B)).card) ≤
      (n:ℝ) ^ (2 + ε - h) * A.activeLoss q.B (powerBudget n h) := by
  apply le_trans _ b.mixer
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hv' := A.le_activeLoss (B := q.B) (v := v) (H := q.T) (by
    rw [List.length_append]
    have := b.select.short
    omega)
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : A.rank q.B ≤ A.activeLoss q.B q.T +
    (A.act (A.fullImage q.B) (v ++ q.B)).card)

theorem physical {v : List ι} (hv : v.length ≤ powerBudget n h) :
    (A.rank q.B : ℝ) - (A.act (A.fullImage q.B) v).card ≤ (n:ℝ) ^ (1 + h - p + ε) := by
  have hx := A.loss_le_activeLoss (b.toGood.duration.trans b.fits) hv
  apply le_trans _ b.upper
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : A.rank q.B ≤ A.activeLoss q.B (powerBudget n h) +
    (A.act (A.fullImage q.B) v).card)

end Cerny.Scale.Point.Band

namespace Cerny.Scale.Common

universe u

variable {S : Sequence.{u}} {D : S.ProfileDrop}
    {q : (j : ℕ) → Point (S.Letter j)} {ρ : ℝ} (c : Common D q ρ)

include c

/-- S1.20. The choice of j is uniform over the whole closed interval,
including any sequence of observation exponents in that interval. -/
theorem uniform_loss {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ h : ℝ, 2 + ε ≤ h → h ≤ D.p - ε →
      (q j).Band (S.A j) ρ D.p ε h := by
  by_cases hnb : 2 + ε ≤ D.p - ε
  · have hk : 2 < D.p - ε / 2 := by linarith
    have ht : Tendsto (fun j => (S.n j:ℝ) ^ (ε / 2)) atTop atTop :=
      (tendsto_rpow_atTop (half_pos he)).comp S.size_tendsto
    filter_upwards [c.good, c.short (2 + ε / 2) (by linarith),
      c.small hk (by linarith), ht.eventually (eventually_ge_atTop 80)] with j g hb hs hx
    exact fun _ hh hh' => g.band (S.real_size_one j) he hx hb hs hh hh'
  · exact Eventually.of_forall (fun _ _ hh hh' => False.elim (hnb (hh.trans hh')))

end Cerny.Scale.Common
