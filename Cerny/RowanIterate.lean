module

public import Cerny.RowanTrial

/-!
# Rowan (8). Termination of the fixed-level argument
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan.Trial

open Stat

universe u

variable {B c v₀ : ℝ}

theorem iterate (hB : 0 < B) (hc : 0 < c) (hv₀ : 0 < v₀) (m : ℕ) :
    ∃ t τ R : ℝ, 0 < t ∧ t ≤ v₀ ∧ 0 < τ ∧
      ∀ {n N : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {r : ℝ} (q : Trial A B c v₀ r N),
        q.motionLoss ≤ τ → R ≤ r → r^m ≤ time A q.p q.G B t N := by
  induction m with
  | zero =>
    refine ⟨v₀, 1, 1, hv₀, le_rfl, one_pos, ?_⟩
    intro n N ι A r q _ hr
    rw [pow_zero]
    exact (one_le_pow₀ hr).trans (q.start v₀ hv₀ le_rfl)
  | succ m ih =>
    obtain ⟨v, τ, R, hv, hv₀', hτ, ih⟩ := ih
    obtain ⟨t, η, S, ht, ht', hη, hlevel⟩ := level.{u} hB hc hv
    refine ⟨t, min τ η, max R S, ht, ht'.trans hv₀', lt_min hτ hη, ?_⟩
    intro n N ι A r q hm hr
    rw [le_min_iff] at hm
    rw [max_le_iff] at hr
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih q hm.1 hr.1) q.bounds.pos.le).trans
      (hlevel q hv₀' hm.2 hr.2).le

/-- No trial with a cap bounded by a fixed power of r can have
arbitrarily small motion loss and arbitrarily large r. -/
theorem bound (hB : 0 < B) (hc : 0 < c) (hv₀ : 0 < v₀) (m : ℕ) :
    ∃ τ R : ℝ, 0 < τ ∧
      ∀ {n N : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {r : ℝ} (q : Trial A B c v₀ r N),
        q.motionLoss ≤ τ → R ≤ r → r^m ≤ (N : ℝ) := by
  obtain ⟨t, τ, R, _, _, hτ, h⟩ := iterate.{u} hB hc hv₀ m
  refine ⟨τ, R, hτ, ?_⟩
  intro n N ι A r q hm hr
  exact (h q hm hr).trans (time_upper _ _ _ _ _ _)

end Cerny.Rowan.Trial
