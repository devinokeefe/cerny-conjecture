module

public import Cerny.CorrectionPhysical
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Case B, Parts 7–8. Quantitative power comparisons

All estimates use a common real base s ≥ 2 and integer exponents.
Later n = s^N with N a fixed positive integer. A sum costs one power,
and rounding a nonnegative power up to an integer costs at most one.
-/

@[expose] public section
noncomputable section

namespace Cerny.Margin

/-- A nonnegative quantity bounded above by a power of the common base. -/
structure Up (s : ℝ) (i : ℤ) (x : ℝ) : Prop where
  base : 2 ≤ s
  nonneg : 0 ≤ x
  bound : x ≤ s ^ i

/-- A lower bound at the same base. -/
structure Low (s : ℝ) (i : ℤ) (x : ℝ) : Prop where
  base : 2 ≤ s
  bound : s ^ i ≤ x

variable {s x y : ℝ} {i j k : ℤ} {m n : ℕ}

theorem Up.pos (h : Up s i x) : 0 < s := by linarith [h.base]
theorem Low.positive (h : Low s i x) : 0 < s := by linarith [h.base]
theorem Low.pos (h : Low s i x) : 0 < x := (zpow_pos h.positive _).trans_le h.bound

theorem Up.power (hs : 2 ≤ s) (i : ℤ) : Up s i (s ^ i) :=
  ⟨hs, (zpow_pos (by linarith : 0 < s) _).le, le_rfl⟩

theorem Low.power (hs : 2 ≤ s) (i : ℤ) : Low s i (s ^ i) := ⟨hs, le_rfl⟩

theorem Up.one (hs : 2 ≤ s) : Up s 0 1 := ⟨hs, zero_le_one, by simp⟩
theorem Low.one (hs : 2 ≤ s) : Low s 0 1 := ⟨hs, by simp⟩

theorem Up.base_bound (hs : 2 ≤ s) (hx : 0 ≤ x) (hx' : x ≤ s) : Up s 1 x :=
  ⟨hs, hx, by simpa using hx'⟩

theorem Up.two (hs : 2 ≤ s) : Up s 1 2 := Up.base_bound hs (by norm_num) hs

theorem Up.mono (h : Up s i x) (hij : i ≤ j) : Up s j x :=
  ⟨h.base, h.nonneg, h.bound.trans (zpow_le_zpow_right₀ (by linarith [h.base]) hij)⟩

theorem Low.mono (h : Low s i x) (hji : j ≤ i) : Low s j x :=
  ⟨h.base, (zpow_le_zpow_right₀ (by linarith [h.base]) hji).trans h.bound⟩

theorem Up.weaken (h : Up s i x) (hy : 0 ≤ y) (hyx : y ≤ x) : Up s i y :=
  ⟨h.base, hy, hyx.trans h.bound⟩

theorem Low.strengthen (h : Low s i x) (hxy : x ≤ y) : Low s i y :=
  ⟨h.base, h.bound.trans hxy⟩

theorem Up.le (h : Up s i x) (g : Low s j y) (hij : i ≤ j) : x ≤ y :=
  (h.mono hij).bound.trans g.bound

theorem Up.lt (h : Up s i x) (g : Low s j y) (hij : i < j) : x < y :=
  h.bound.trans_lt ((zpow_lt_zpow_right₀ (by linarith [h.base]) hij).trans_le g.bound)

theorem Up.mul (h : Up s i x) (g : Up s j y) : Up s (i+j) (x*y) := by
  refine ⟨h.base, mul_nonneg h.nonneg g.nonneg, ?_⟩
  rw [zpow_add₀ h.pos.ne']
  exact mul_le_mul h.bound g.bound g.nonneg (zpow_pos h.pos _).le

theorem Low.mul (h : Low s i x) (g : Low s j y) : Low s (i+j) (x*y) := by
  refine ⟨h.base, ?_⟩
  rw [zpow_add₀ h.positive.ne']
  exact mul_le_mul h.bound g.bound (zpow_pos h.positive _).le h.pos.le

theorem Up.div (h : Up s i x) (g : Low s j y) : Up s (i-j) (x/y) := by
  refine ⟨h.base, div_nonneg h.nonneg g.pos.le, ?_⟩
  rw [zpow_sub₀ h.pos.ne']
  exact div_le_div₀ (zpow_pos h.pos _).le h.bound (zpow_pos h.pos _) g.bound

theorem Up.add (h : Up s i x) (g : Up s j y) : Up s (max i j + 1) (x+y) := by
  refine ⟨h.base, add_nonneg h.nonneg g.nonneg, ?_⟩
  rw [zpow_add₀ h.pos.ne', zpow_one]
  have ha := (h.mono (le_max_left i j)).bound
  have hb := (g.mono (le_max_right i j)).bound
  linarith [mul_le_mul_of_nonneg_left h.base (zpow_pos h.pos (max i j)).le]

theorem Up.pow (h : Up s i x) (m : ℕ) : Up s (i * m) (x ^ m) := by
  refine ⟨h.base, pow_nonneg h.nonneg m, ?_⟩
  rw [zpow_mul, zpow_natCast]
  exact pow_le_pow_left₀ h.nonneg h.bound _

theorem Low.pow (h : Low s i x) (m : ℕ) : Low s (i * m) (x ^ m) := by
  refine ⟨h.base, ?_⟩
  rw [zpow_mul, zpow_natCast]
  exact pow_le_pow_left₀ (zpow_pos h.positive _).le h.bound _

def rounded (s : ℝ) (i : ℤ) : ℕ := ⌈s ^ i⌉₊

theorem rounded_low (hs : 2 ≤ s) (i : ℤ) : Low s i (rounded s i) :=
  ⟨hs, Nat.le_ceil _⟩

theorem rounded_up (hs : 2 ≤ s) (i : ℤ) (hi : 0 ≤ i) : Up s (i+1) (rounded s i) := by
  have h := Up.power hs i
  have g := h.add (Up.one hs)
  rw [max_eq_left hi] at g
  exact g.weaken (Nat.cast_nonneg _) (Nat.ceil_lt_add_one h.nonneg).le

theorem half_low (hs : 2 ≤ s) {x : ℝ} (hx : 1 / 2 ≤ x) : Low s (-1) x := by
  refine ⟨hs, le_trans ?_ hx⟩
  rw [zpow_neg, zpow_one, one_div]
  exact (inv_le_inv₀ (by linarith : 0 < s) (by norm_num)).mpr hs

end Cerny.Margin
