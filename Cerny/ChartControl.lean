module

public import Cerny.ChartPhysical
public import Cerny.ChartScaleBounds

/-!
# Case B, Part 6.3. Parameters for a fixed trajectory

The trajectory exponent K is fixed using only the density. The number
of rounds ℓ and both saving factors are common to all automata of the
specified size.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

structure Control (n : ℕ) (δ x s ε : ℝ) where
  K : ℕ
  ℓ : ℕ
  hn : 0 < n
  density : 0 < δ
  scale : 1 ≤ s
  large : 1 < δ * s
  ratio : 2 * (443 + 2 / δ) * s ≤ x
  mixer : ε ≤ 1 / x
  rounds : n ≤ 2 ^ ℓ
  pos : 0 < ℓ
  cost : 6 * (ℓ : ℝ) * s ≤ x
  exponent : 4 ≤ (K : ℝ) * (δ / 100)
  rare : (2 : ℝ) ^ K * (1 + 2 / (δ / 100 * δ)) ≤ s

namespace Control

variable {n : ℕ} {δ x s ε : ℝ} (c : Control n δ x s ε)

include c in
theorem le : s ≤ x := by
  have ht : (1 : ℝ) ≤ 6 * c.ℓ := by exact_mod_cast (show 1 ≤ 6 * c.ℓ by have := c.pos; omega)
  exact (le_mul_of_one_le_left (zero_le_one.trans c.scale) ht).trans c.cost

theorem budget {K L : ℕ} (hm : (K : ℝ) * x ≤ 2 * L) :
    ((c.ℓ * (3 * K) : ℕ) : ℝ) * s ≤ L ∧ c.ℓ * (3 * K) ≤ L ∧ 3 * K ≤ c.ℓ * (3 * K) := by
  have hb : ((c.ℓ * (3 * K) : ℕ) : ℝ) * s ≤ L := by
    push_cast
    linarith only [hm, mul_le_mul_of_nonneg_left c.cost (Nat.cast_nonneg K : 0 ≤ (K : ℝ))]
  refine ⟨hb, Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg _) c.scale).trans hb), ?_⟩
  exact Nat.le_mul_of_pos_left _ c.pos

end Control

end Cerny.Chart
