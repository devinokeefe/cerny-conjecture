module

public import Cerny.CorrectionPowers

/-!
# Case B, Part 7. Numerical data for the code

At base s, round the bounds on exceptional origins, omitted labels
and dimension upward. The iteration count is N, fixed before n.
-/

@[expose] public section
noncomputable section

namespace Cerny.Margin

/-- One common unit of exponent slack. -/
structure Base (s : ℝ) (N n : ℕ) : Prop where
  large : 4096 ≤ N
  fixed : (N : ℝ) ≤ s
  scale : (n : ℝ) = s ^ (N : ℤ)

variable {s : ℝ} {N n : ℕ}

namespace Base

variable (h : Base s N n)

include h

theorem room : 4096 ≤ s := le_trans (by exact_mod_cast h.large) h.fixed
theorem two : 2 ≤ s := by linarith [h.room]
theorem pos : 0 < s := by linarith [h.room]
theorem one : 1 ≤ s := by linarith [h.room]
theorem cardinal : Up s N n := ⟨h.two, Nat.cast_nonneg _, h.scale.le⟩
theorem lower : Low s N n := ⟨h.two, h.scale.ge⟩
theorem constant : Up s 1 N := Up.base_bound h.two (Nat.cast_nonneg _) h.fixed
theorem mask : Up s 2 (9 * s) :=
  (Up.base_bound h.two (by norm_num) (by linarith [h.room])).mul
    (Up.base_bound h.two h.pos.le le_rfl)
theorem mass : Up s 6 (rounded s 5) := rounded_up h.two 5 (by decide)

end Base

/-- Bounding the accumulated error at a fixed physical cap C, while
the mask error may grow like s². -/
theorem accumulated_scale {H C M : ℝ}
    (hh : 0 ≤ H) (hc : H ≤ C) (hm : 0 ≤ M) (l : ℕ) :
    0 ≤ Code.accumulated (1 + 2 * H) (2 * H * M) l ∧
    Code.accumulated (1 + 2 * H) (2 * H * M) l ≤
      Code.accumulated (1 + 2 * C) (2 * C) l * M := by
  have hC := hh.trans hc
  induction l with
  | zero => simp [Code.accumulated]
  | succ l ih =>
    simp only [Code.accumulated]
    rw [add_mul (2 * C), mul_assoc (1 + 2 * C)]
    refine ⟨add_nonneg (by positivity) (mul_nonneg (by positivity) ih.1), ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hm)
      (mul_le_mul (by linarith) ih.2 ih.1 (by positivity))

theorem Base.accumulated (h : Base s N n) {H C : ℝ}
    (hh : 0 ≤ H) (hc : H ≤ C)
    (hl : Code.accumulated (1 + 2 * C) (2 * C) N ≤ s) :
    Code.accumulated (1 + 2 * H) (2 * H * (9*s)) N + 1 ≤ s ^ (4 : ℤ) := by
  have hA := h.mask
  obtain ⟨hn, hu⟩ := accumulated_scale hh hc hA.nonneg N
  have hi := hu.trans (mul_le_mul_of_nonneg_right hl hA.nonneg)
  have hs := Up.base_bound h.two h.pos.le le_rfl
  exact (((hs.mul hA).weaken hn hi).add (Up.one h.two)).bound

theorem Base.small (h : Base s N n) {i : ℤ} {x : ℝ} (hx : Up s i x) (hi : i ≤ -1) :
    x ≤ 1 / 16 := by
  refine (hx.mono hi).bound.trans ?_
  rw [zpow_neg, zpow_one, one_div]
  exact (inv_le_inv₀ h.pos (by norm_num)).mpr (by linarith [h.room])


theorem Up.nmul {i j : ℤ} {x y : ℕ} (h : Up s i x) (g : Up s j y) :
    Up s (i + j) ((x * y : ℕ) : ℝ) := by
  rw [Nat.cast_mul]
  exact h.mul g

theorem Up.nadd {i j : ℤ} {x y : ℕ} (h : Up s i x) (g : Up s j y) :
    Up s (max i j + 1) ((x + y : ℕ) : ℝ) := by
  rw [Nat.cast_add]
  exact h.add g

theorem Up.ntwo (hs : 2 ≤ s) : Up s 1 ((2 : ℕ) : ℝ) := by
  norm_num
  exact Up.two hs

theorem Up.none (hs : 2 ≤ s) : Up s 0 ((1 : ℕ) : ℝ) := by
  rw [Nat.cast_one]
  exact Up.one hs

end Cerny.Margin
