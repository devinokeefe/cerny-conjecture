module

public import Cerny.PhaseDiffuseReady

/-!
# G18. A single growing scalar for all quantitative margins

Set x = n^δ after choosing δ independently of the terminal partition.
All further inequalities are stated as finite estimates.
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Real (log exp)

def depth (x : ℝ) := ⌈x^18⌉₊
def samples (n : ℕ) (x : ℝ) := ⌈(n:ℝ)/x^5⌉₊
def edges (n : ℕ) (x : ℝ) := ⌈(n:ℝ)/x^2⌉₊
def slots (x : ℝ) := ⌈x^2⌉₊
def tol (x : ℝ) := 1 / x^2
def peak (x : ℝ) := 1 / x^8

structure Box (n k : ℕ) (x : ℝ) : Prop where
  large : 2 ≤ n
  pos : 1 ≤ k
  bound : (k:ℝ)^2 ≤ x
  big : 128 ≤ x
  log_bound : 128 * log n ≤ x
  room : x^48 ≤ (n:ℝ)

namespace Box

variable {n k D : ℕ} {x : ℝ} (h : Box n k x)

theorem ceil_upper {y : ℝ} (hy : 1 ≤ y) : (⌈y⌉₊:ℝ) ≤ 2 * y := by
  linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hy), hy]

include h

theorem xpos : 0 < x := lt_of_lt_of_le (by norm_num) h.big
theorem xone : 1 ≤ x := le_trans (by norm_num) h.big
theorem n_one : (1:ℝ) ≤ n := by exact_mod_cast (by have := h.large; omega : 1 ≤ n)
theorem npos : 0 < (n:ℝ) := zero_lt_one.trans_le h.n_one
theorem tight : x ≤ n := (le_self_pow₀ h.xone (by decide : (48:ℕ) ≠ 0)).trans h.room

theorem power {i : ℕ} (hi : i ≤ 48) : x^i ≤ (n:ℝ) :=
  (pow_le_pow_right₀ h.xone hi).trans h.room

theorem ratio {i : ℕ} (hi : i ≤ 48) : 1 ≤ (n:ℝ)/x^i :=
  (one_le_div (pow_pos h.xpos _)).mpr (h.power hi)

theorem depth_up : (depth x : ℝ) ≤ 2 * x^18 := ceil_upper (one_le_pow₀ h.xone)

theorem depth_room : (depth x : ℝ) ≤ x^19 := by
  apply h.depth_up.trans
  rw [show x^19 = x*x^18 from pow_succ' x 18]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.big]) (pow_nonneg h.xpos.le _)

theorem samples_up : (samples n x : ℝ) ≤ 2 * ((n:ℝ)/x^5) := ceil_upper (h.ratio (by decide))

theorem edges_up : (edges n x : ℝ) ≤ 2 * ((n:ℝ)/x^2) := ceil_upper (h.ratio (by decide))

theorem edges_pos : 0 < edges n x := by
  apply Nat.cast_pos (α := ℝ) |>.mp
  exact (zero_lt_one.trans_le (h.ratio (by decide : 2 ≤ 48))).trans_le (Nat.le_ceil _)

theorem slots_up : (slots x : ℝ) ≤ 2 * x^2 := ceil_upper (one_le_pow₀ h.xone)

theorem slots_low : 2 * x ≤ (slots x : ℝ) := by
  apply le_trans _ (Nat.le_ceil (x^2))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.big]) h.xpos.le

theorem k_bound : (k:ℝ) ≤ x := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h.pos
  exact (le_self_pow₀ hk (by decide : (2:ℕ) ≠ 0)).trans h.bound

theorem slots_k : k ≤ slots x := by
  apply (Nat.cast_le (α := ℝ)).mp
  linarith only [h.k_bound, h.slots_low, h.xpos]

theorem peak_pos : 0 < peak x := one_div_pos.mpr (pow_pos h.xpos _)

theorem tol_pos : 0 < tol x := one_div_pos.mpr (pow_pos h.xpos _)

theorem peak_one : peak x ≤ 1 :=
  (div_le_one (pow_pos h.xpos _)).mpr (one_le_pow₀ h.xone)

theorem peak_tol : peak x ≤ tol x :=
  one_div_le_one_div_of_le (pow_pos h.xpos _) (pow_le_pow_right₀ h.xone (by decide))

theorem rho : (n:ℝ)^(-12:ℝ) ≤ peak x := by
  rw [Real.rpow_neg h.npos.le, show (12:ℝ) = ↑(12:ℕ) by norm_num, Real.rpow_natCast,
    ← one_div]
  exact one_div_le_one_div_of_le (pow_pos h.xpos _)
    ((h.power (by decide)).trans (le_self_pow₀ h.n_one (by decide)))

theorem edge_loss (hd : (D:ℝ) ≤ (n:ℝ)/x^48) : D ≤ edges n x := by
  apply (Nat.cast_le (α := ℝ)).mp
  refine hd.trans ((div_le_div_of_nonneg_left h.npos.le (pow_pos h.xpos _)
    (pow_le_pow_right₀ h.xone (by decide : 2 ≤ 48))).trans (Nat.le_ceil _))

theorem ten_tol : 8*tol x + 2*tol x ≤ x⁻¹ := by
  unfold tol
  have := h.xpos
  field_simp
  linarith only [h.big]

end Box

end Cerny.Diffuse
