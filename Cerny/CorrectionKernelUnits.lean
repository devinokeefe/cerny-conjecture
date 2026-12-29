module

public import Cerny.CorrectionUnits

/-!
# Case B, Part 8. Estimates in common units

All threshold powers and residuals below are uniform over the chart.
-/

@[expose] public section
noncomputable section

namespace Cerny.Margin

variable {s χ δ k H γ ε ζ : ℝ} {N n f m r b : ℕ}

/-- B8.2.29. The near equality between chart and protected sizes
bounds the deficit of the entire shifted kernel. -/
theorem Base.kernel (h : Base s N n) (hχ : 3 / 4 ≤ χ)
    (heq : (f : ℝ) = r * χ) (hk : Up s 1 k) (hH : Up s 2 H)
    (hδ : Up s (-1000) δ) (hε : Up s (-1000) ε)
    (hm : m ≤ n) (hr : k * r - m ≤ n * ε) :
    KernelBudget m n f χ δ k H ε (k + s ^ (-990 : ℤ)) (s ^ (-980 : ℤ)) := by
  have hx := half_low h.two (x := χ) (by linarith only [hχ])
  have hx' := hx.pos
  refine ⟨hk.nonneg, hH.nonneg, ?_, ?_⟩
  · rw [show (k * (χ + δ) + H * ε) / χ = k + (k * δ + H * ε) / χ by
      field_simp
      ring]
    exact add_le_add le_rfl
      ((((hk.mul hδ).add (hH.mul hε)).div hx).le (Low.power h.two (-990)) (by decide))
  have hu := h.cardinal.weaken (Nat.cast_nonneg m) (Nat.cast_le.mpr hm)
  calc
    _ = m * s ^ (-990 : ℤ) + k * (k * r - m) + 2 * k * m * δ / χ := by
      rw [heq]
      field_simp
      ring
    _ ≤ m * s ^ (-990 : ℤ) + k * (n * ε) + 2 * k * m * δ / χ :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hk.nonneg)) le_rfl
    _ ≤ _ := by
      have h₁ := hu.mul (Up.power h.two (-990))
      have h₂ := hk.mul (h.cardinal.mul hε)
      have h₃ := ((((Up.two h.two).mul hk).mul hu).mul hδ).div hx
      exact ((h₁.add h₂).add h₃).le (h.lower.mul (Low.power h.two (-980))) (by omega)

end Cerny.Margin
