module

public import Cerny.Effective.Vendor.B.RowanTrial

/-!
# Rowan (8). Termination of the fixed-level argument

Modified copy: the witnesses of `iterate` and `bound` are named by the
recursive definitions `iterT`, `iterTau`, `iterR`, so the statements are
universal instead of existential.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Rowan.Trial

open Cerny Cerny.Rowan

open Stat

universe u

variable {B c v₀ : ℝ}

/-- The threshold after `m` levels. -/
def iterT (B c v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | m+1 => levelT B c (iterT B c v₀ m)

/-- The tolerated motion loss for `m` levels. -/
def iterTau (B c v₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => min (iterTau B c v₀ m) (levelS c (iterT B c v₀ m))

/-- The required growth factor for `m` levels. -/
def iterR (B c v₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => max (iterR B c v₀ m) (levelR B c (iterT B c v₀ m))

theorem iterate (hB : 0 < B) (hc : 0 < c) (hv₀ : 0 < v₀) (m : ℕ) :
    0 < iterT B c v₀ m ∧ iterT B c v₀ m ≤ v₀ ∧ 0 < iterTau B c v₀ m ∧
      ∀ {n N : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {r : ℝ} (q : Trial A B c v₀ r N),
        q.motionLoss ≤ iterTau B c v₀ m → iterR B c v₀ m ≤ r →
          r^m ≤ time A q.p q.G B (iterT B c v₀ m) N := by
  induction m with
  | zero =>
    refine ⟨hv₀, le_rfl, one_pos, ?_⟩
    intro n N ι A r q _ hr
    rw [pow_zero]
    exact (one_le_pow₀ hr).trans (q.start v₀ hv₀ le_rfl)
  | succ m ih =>
    obtain ⟨hv, hv₀', hτ, ih⟩ := ih
    obtain ⟨ht, ht', hη, hlevel⟩ := level.{u} hB hc hv
    refine ⟨ht, ht'.trans hv₀', lt_min hτ hη, ?_⟩
    intro n N ι A r q hm hr
    change q.motionLoss ≤ min _ _ at hm
    change max _ _ ≤ r at hr
    rw [le_min_iff] at hm
    rw [max_le_iff] at hr
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih q hm.1 hr.1) q.bounds.pos.le).trans
      (hlevel q hv₀' hm.2 hr.2).le

/-- No trial with a cap bounded by a fixed power of r can have
arbitrarily small motion loss and arbitrarily large r. -/
theorem bound (hB : 0 < B) (hc : 0 < c) (hv₀ : 0 < v₀) (m : ℕ) :
    0 < iterTau B c v₀ m ∧
      ∀ {n N : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {r : ℝ} (q : Trial A B c v₀ r N),
        q.motionLoss ≤ iterTau B c v₀ m → iterR B c v₀ m ≤ r → r^m ≤ (N : ℝ) := by
  obtain ⟨_, _, hτ, h⟩ := iterate.{u} hB hc hv₀ m
  refine ⟨hτ, ?_⟩
  intro n N ι A r q hm hr
  exact (h q hm hr).trans (time_upper _ _ _ _ _ _)

end Cerny.Effective.Rowan.Trial
