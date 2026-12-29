module

public import Cerny.CorrectionUnits

/-!
# Case B, Part 6.4. Retention and chart estimates in common units

The terminal constants depend only on the density. The remaining
errors use the same unit as the code and extension arguments.
-/

@[expose] public section
noncomputable section

namespace Cerny.Margin

variable {s α E ε : ℝ} {N n r K f B T : ℕ}

/-- The density controls the rank and the cost of the upper-test cutoff. -/
structure Density (s α : ℝ) (K : ℕ) : Prop where
  pos : 0 < α
  cutoff : 16 ≤ (K : ℝ) * α
  upper : (K : ℝ) ≤ s
  rate : 100 / α ≤ s

namespace Density

variable (a : Density s α K)

include a

theorem Kpos : 0 < K := by
  by_contra! h
  have ht := a.cutoff
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at ht
  norm_num at ht

theorem sup (h : Base s N n) : Up s 1 K :=
  Up.base_bound h.two (Nat.cast_nonneg _) a.upper

theorem fee (h : Base s N n) : Low s (-1) (α / 100) := by
  refine ⟨h.two, ?_⟩
  rw [zpow_neg, zpow_one, inv_le_iff_one_le_mul₀ h.pos]
  linarith only [(div_le_iff₀ a.pos).mp a.rate]

theorem rank (h : Base s N n) (hr : α * n ≤ r) : Low s (N-1) r := by
  have ha := (a.fee h).strengthen (show α / 100 ≤ α by linarith only [a.pos])
  exact ((ha.mul h.lower).strengthen hr).mono (by omega)

theorem cap (h : Base s N n) {k : ℝ} (hk : 0 ≤ k) (hu : k * α ≤ 2) : Up s 1 k := by
  apply Up.base_bound h.two hk
  exact le_trans ((le_div_iff₀ a.pos).mpr (hu.trans (by norm_num : (2 : ℝ) ≤ 100))) a.rate

theorem fraction (h : Base s N n) (hr : α * n ≤ r) (hE : Up s 1 E)
    (hf : (r : ℝ) - 3 * E ≤ (f : ℝ) + (n : ℝ) / K + 9 * E / (α / 100)) :
    3 / 4 ≤ (f : ℝ) / r := by
  have ht := a.rank h hr
  have hl : (n : ℝ) / K ≤ (r : ℝ) / 16 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr a.Kpos)]
    have hu := mul_le_mul_of_nonneg_right a.cutoff (Nat.cast_nonneg n)
    have hv := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg K)
    linarith only [hu, hv]
  have hu := Up.base_bound h.two (by norm_num : (0:ℝ) ≤ 3)
    (show (3:ℝ) ≤ s by linarith only [h.room])
  have hv := Up.base_bound h.two (by norm_num : (0:ℝ) ≤ 9)
    (show (9:ℝ) ≤ s by linarith only [h.room])
  have hn := h.large
  have hq := h.small (((hu.mul hE).add ((hv.mul hE).div (a.fee h))).div ht) (by omega)
  rw [div_le_iff₀ ht.pos] at hq
  rw [le_div_iff₀ ht.pos]
  linarith only [hl, hq, hf, ht.pos]

end Density

namespace Base

variable (h : Base s N n)

include h

theorem atom (hr : Low s (N-1) r) (hε : Up s (-(N:ℤ)) ε) :
    ε + (1:ℝ) / r ≤ s ^ (-(N:ℤ) + 2) := by
  exact (hε.add ((Up.one h.two).div hr)).le (Low.power h.two _) (by omega)

theorem retained (hr : Low s (N-1) r) (hE : Up s 1 E) (hε : Up s (-(N:ℤ)) ε) :
    r * ε + 9 * E ≤ r * s ^ (-1000:ℤ) := by
  have hn := h.large
  have hv := Up.base_bound h.two (by norm_num : (0:ℝ) ≤ 9)
    (show (9:ℝ) ≤ s by linarith only [h.room])
  have hc := (hε.add ((hv.mul hE).div hr)).le (Low.power h.two (-1000)) (by omega)
  rw [← le_sub_iff_add_le', div_le_iff₀ hr.pos] at hc
  linarith only [hc]

theorem horizon (hγ : Low s 1000 ε) (hB : (B:ℝ) * ε ≤ T) :
    ((rounded s 5)^2 + 2) * (5 * B) ≤ T := by
  have hf := Up.base_bound h.two (by norm_num : (0:ℝ) ≤ 5)
    (show (5:ℝ) ≤ s by linarith only [h.room])
  have hu := (((h.mass.pow 2).add (Up.two h.two)).mul hf).le hγ (by decide)
  rw [← mul_assoc]
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)).trans ((mul_comm _ _).le.trans hB)

end Base

end Cerny.Margin
