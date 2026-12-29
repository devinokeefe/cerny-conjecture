module

public import Cerny.PhaseMenus

/-!
# B.4. Scale parameters for the finite calculation

At state size n we take r = n^(θ/200) and R = n^(θ/8).
Letter budgets have denominator R^a, with a = 8j for a saving jθ.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales

open Real

structure Sizes (n : ℕ) (r R : ℝ) : Prop where
  minor : 1000000 ≤ r
  major : r ^ 25 ≤ R
  large : R ^ 50000 ≤ n
  log : Real.log (n + 1 : ℝ) ≤ r

def letters (n : ℕ) (R : ℝ) (a : ℕ) := ⌊(n : ℝ) ^ 2 / R ^ a⌋₊
def horizon (n : ℕ) (R : ℝ) := letters n R 32
def reserve (n : ℕ) (R : ℝ) := horizon n R / 2
def path (n : ℕ) (R : ℝ) := horizon n R / 10
def shift (n : ℕ) (R : ℝ) := (path n R : ℝ) / 10

def marks (R : ℝ) := ⌊R⌋₊
def cuts (R : ℝ) := ⌈R ^ 40⌉₊
def slots (R : ℝ) := ⌊R ^ 48⌋₊
def sensitivity (R : ℝ) := 1 / R ^ 160
def lists (R : ℝ) := ⌈R ^ 880⌉₊
def cap (R : ℝ) := ⌈R ^ 257⌉₊
def secondCap (R : ℝ) := ⌈R ^ 1441⌉₊
def pairs (R : ℝ) := ⌈R ^ 1160⌉₊
def stages (R : ℝ) := ⌈R ^ 1200⌉₊
def fan (R : ℝ) := ⌈R ^ 3200⌉₊

namespace Sizes

variable {n : ℕ} {r R : ℝ} (h : Sizes n r R)

include h

lemma r1 : 1 ≤ r := by linarith [h.minor]
lemma rpos : 0 < r := zero_lt_one.trans_le h.r1
lemma r_le_R : r ≤ R := by
  simpa using (pow_le_pow_right₀ h.r1 (show 1 ≤ 25 by omega)).trans h.major

lemma R1 : 1 ≤ R := h.r1.trans h.r_le_R
lemma Rpos : 0 < R := zero_lt_one.trans_le h.R1
lemma Rbig : 1000000 ≤ R := h.minor.trans h.r_le_R

lemma R_le_n : R ≤ n := by
  simpa using (pow_le_pow_right₀ h.R1 (show 1 ≤ 50000 by omega)).trans h.large

lemma n1 : 1 ≤ (n : ℝ) := h.R1.trans h.R_le_n
lemma npos : 0 < (n : ℝ) := zero_lt_one.trans_le h.n1

lemma grow {x : ℝ} (hx : x ≤ 1000000) {a b : ℕ} (hab : a < b) :
    x * R ^ a ≤ R ^ b := by
  calc
    _ ≤ R * R ^ a := mul_le_mul_of_nonneg_right (hx.trans h.Rbig) (pow_nonneg h.Rpos.le _)
    _ = R ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h.R1 hab

lemma ceil_pow (a : ℕ) : (⌈R ^ a⌉₊ : ℝ) ≤ R ^ (a + 1) := by
  have ha : 1 ≤ R ^ a := one_le_pow₀ h.R1
  have hb := Nat.ceil_lt_add_one (pow_nonneg h.Rpos.le a)
  exact le_trans (by linarith : (⌈R ^ a⌉₊ : ℝ) ≤ 2 * R ^ a)
    (h.grow (by norm_num) (Nat.lt_succ_self a))

end Sizes

end Cerny.Phase.Scales
