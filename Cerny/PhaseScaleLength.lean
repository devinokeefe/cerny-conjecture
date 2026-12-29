module

public import Cerny.PhaseScaleMenu

/-!
# B.4. Physical margins and scalar costs for the prior estimate
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales

open Real

def priorLevels (r : ℝ) := ⌈10 * r⌉₊
def tolerance (n : ℕ) := 1 / (n : ℝ) ^ 2
def slopeCost (n : ℕ) (r R : ℝ) := r ^ 2 * R ^ 32 / n

namespace Sizes

variable {n : ℕ} {r R P : ℝ} (h : Sizes n r R)

include h

lemma horizon_many : 100 ≤ horizon n R := by
  have hR := h.Rpos
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  push_cast
  exact ((h.grow (by norm_num : (100 : ℝ) ≤ 1000000)
    (by decide : 32 < 50000)).trans h.large).trans (by nlinarith [h.n1])

lemma shift_pos : 0 < shift n R := by
  have h₁ := h.horizon_many
  have h₂ : 0 < path n R := by unfold path; omega
  unfold shift
  positivity

omit h in
lemma shift_small : 2 * shift n R ≤ (path n R : ℝ) := by
  unfold shift
  linarith [Nat.cast_nonneg (α := ℝ) (path n R)]

omit h in
lemma path_short : path n R ≤ horizon n R := Nat.div_le_self _ _

lemma area : (n : ℝ) ^ 2 ≤ 400 * shift n R * R ^ 32 := by
  have hp := h.Rpos
  have hh : (n : ℝ) ^ 2 / R ^ 32 < (horizon n R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv := (div_lt_iff₀ (by positivity)).mp hh
  apply hv.le.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hn : horizon n R + 1 ≤ 40 * path n R := by
    unfold path
    have := h.horizon_many
    omega
  have hr : (horizon n R : ℝ) + 1 ≤ 40 * (path n R : ℝ) := by exact_mod_cast hn
  unfold shift
  linarith

lemma prior_shift : Real.log (n + 1 : ℝ) * (n / shift n R) ≤ slopeCost n r R := by
  have hn := h.npos
  have hs := h.shift_pos
  have hr := h.rpos
  have hR := h.Rpos
  apply (mul_le_mul_of_nonneg_right h.log (by positivity : 0 ≤ (n : ℝ) / shift n R)).trans
  rw [slopeCost, ← mul_div_assoc, div_le_div_iff₀ hs hn]
  have hh : 400 * r ≤ r ^ 2 := by nlinarith [h.minor]
  calc
    _ = r * (n : ℝ) ^ 2 := by ring
    _ ≤ r * (400 * shift n R * R ^ 32) := mul_le_mul_of_nonneg_left h.area hr.le
    _ = 400 * r * R ^ 32 * shift n R := by ring
    _ ≤ _ := by gcongr

lemma cost_nonneg : 0 ≤ slopeCost n r R := by
  have := h.Rpos
  unfold slopeCost
  positivity

lemma cost_small : 50 * slopeCost n r R ≤ 1 / 2 := by
  have hn := h.npos
  have hp := h.Rpos
  have h₁ := pow_le_pow_left₀ h.rpos.le h.r_le_R 2
  rw [slopeCost, ← mul_div_assoc, div_le_div_iff₀ hn (by norm_num)]
  calc
    _ = 100 * (r ^ 2 * R ^ 32) := by ring
    _ ≤ 100 * (R ^ 2 * R ^ 32) := by gcongr
    _ ≤ _ := by
      rw [← pow_add, one_mul]
      exact (h.grow (by norm_num) (by decide)).trans h.large

lemma price_small (hp : 0 ≤ P) (hP : P ≤ r) :
    P / (n : ℝ) ^ 2 * horizon n R < 1 := by
  have hn := h.npos
  have hR := h.Rpos
  have hlen : (horizon n R : ℝ) ≤ n ^ 2 / R ^ 32 := Nat.floor_le (by positivity)
  have hr : r < R := by linarith [h.margin,h.rpos]
  have hl : R ≤ R ^ 32 := by simpa using pow_le_pow_right₀ h.R1 (show 1 ≤ 32 by decide)
  calc
    _ ≤ P / (n : ℝ) ^ 2 * (n ^ 2 / R ^ 32) :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = P / R ^ 32 := by field_simp
    _ < _ := (div_lt_one (by positivity)).mpr ((hP.trans_lt hr).trans_le hl)

lemma price_rate (hP : P ≤ r) : P / (n : ℝ) ^ 2 * n ≤ slopeCost n r R := by
  have hn := h.npos
  have hh : r ≤ r ^ 2 := by nlinarith [h.r1]
  have hs : 1 ≤ R ^ 32 := one_le_pow₀ h.R1
  rw [slopeCost, show P / (n : ℝ) ^ 2 * n = P / n by field_simp]
  exact div_le_div_of_nonneg_right (hP.trans (hh.trans
    (le_mul_of_one_le_right (sq_nonneg _) hs))) hn.le

end Sizes

end Cerny.Phase.Scales
