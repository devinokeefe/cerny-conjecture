module

public import Cerny.PhaseFastPrior
public import Cerny.FanSparseLimit
public import Cerny.PhaseDraw

/-!
# Fast pair mixing, 7. Physical time and counting margins
-/

@[expose] public section
noncomputable section

namespace Cerny.FastPair

open Filter Real

def rounds (n : ℕ) := 13 * Nat.clog 2 n * n
def command (n : ℕ) (τ : ℝ) := powerBudget n (1 + τ) + n
def cutoff (n : ℕ) := powerBudget n (1 / 3)

variable {n K : ℕ} {τ ξ η : ℝ}

/-- FP7.1. The number of rounds majorizes even the unrestricted
transformation count on a logarithmic scale. -/
theorem rounds_large (hn : 2 ≤ n) {Z : Finset (Fin n → Fin n)}
    (hz : 0 < Z.card) : log (Z.card : ℝ) < rounds n := by
  have hn' : 1 < n := hn
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : 0 < (Nat.clog 2 n : ℝ) := Nat.cast_pos.mpr (Nat.clog_pos (by decide) hn')
  have hp : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hlog := Real.log_le_log hn₀ hp
  rw [Real.log_pow] at hlog
  have h₂ : log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hb := Real.log_le_log (Nat.cast_pos.mpr hz)
    (Nat.cast_le.mpr (Finset.card_le_univ Z))
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at hb
  apply hb.trans_lt
  rw [rounds, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm (n : ℝ)]
  apply mul_lt_mul_of_pos_right _ hn₀
  linarith only [hlog, mul_le_of_le_one_right hc.le h₂, hc]

theorem budget_bound (hn : 1 ≤ (n : ℝ))
    (hbig : 3 ≤ (n : ℝ)^τ)
    (hroute : 13 * Nat.clog 2 n * n^2 ≤ powerBudget n (2 + τ)) :
    13 * Nat.clog 2 n * n^2 + rounds n * command n τ ≤ powerBudget n (2 + 3 * τ) := by
  let H := 13 * Nat.clog 2 n * n^2
  have hn' := zero_lt_one.trans_le hn
  have he : rounds n * n = H := by simp only [rounds, H, sq, mul_assoc]
  have hm : (H : ℝ) ≤ (n : ℝ)^(2 + τ) :=
    (Nat.cast_le.mpr hroute).trans (Nat.floor_le (by positivity))
  have hF : (command n τ : ℝ) ≤ 2 * ((n : ℝ) * (n : ℝ)^τ) := by
    rw [command, Nat.cast_add, two_mul]
    have hf : (powerBudget n (1 + τ) : ℝ) ≤ (n : ℝ)^(1 + τ) := Nat.floor_le (by positivity)
    rw [Real.rpow_add hn', Real.rpow_one] at hf
    exact add_le_add hf (le_mul_of_one_le_right hn'.le (by linarith only [hbig]))
  apply Nat.le_floor
  rw [Nat.cast_add, Nat.cast_mul (rounds n)]
  change (H : ℝ) + _ ≤ _
  calc
    _ ≤ (H : ℝ) * (n : ℝ)^τ + (rounds n : ℝ) * (2 * ((n : ℝ) * (n : ℝ)^τ)) :=
      add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hbig]))
        (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _))
    _ = 3 * H * (n : ℝ)^τ := by
      rw [← he, Nat.cast_mul]
      ring
    _ ≤ (n : ℝ)^τ * (n : ℝ)^(2 + τ) * (n : ℝ)^τ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hbig hm (Nat.cast_nonneg _) (by positivity))
        (by positivity)
    _ = _ := by rw [← Real.rpow_add hn', ← Real.rpow_add hn']; congr 1; ring

theorem cutoff_bounds (hn : 1 ≤ (n : ℝ)) (hτ : τ ≤ 1 / 20)
    (hξ : ξ ≤ τ) (hbig : 3 ≤ (n : ℝ)^τ) :
    1 ≤ cutoff n ∧ cutoff n ^ 3 ≤ n ∧ Fan.size n ξ ≤ cutoff n := by
  have hn' := zero_lt_one.trans_le hn
  refine ⟨Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hn (by norm_num)), ?_, ?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg (cutoff n))
      (Nat.floor_le (by positivity : (0:ℝ) ≤ (n:ℝ)^(1/3:ℝ))) 3).trans
    rw [← Real.rpow_mul_natCast hn'.le, Nat.cast_ofNat, show 1/(3:ℝ) * 3 = 1 by norm_num,
      Real.rpow_one]
  apply Nat.le_floor
  have hb := Real.rpow_le_rpow_of_exponent_le hn hξ
  have h : (Fan.size n ξ : ℝ) ≤ 2 * (n : ℝ)^τ := by
    unfold Fan.size
    linarith only [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (n:ℝ)^ξ), hb, hbig]
  apply (h.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hbig] : 2 ≤ (n:ℝ)^τ) (by positivity))).trans
  rw [← Real.rpow_add hn']
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hτ])

/-- FP7.2. The strict reverse-counting gap for every possible terminal set. -/
theorem power_gap (hn : 2 ≤ n) (hK : 0 < K) (hξ : 0 < ξ)
    (hg : exp 1 * (↑(6 * K^2 : ℕ) : ℝ) ≤ (n : ℝ)^(ξ/2))
    {Z : Finset (Fin n → Fin n)} (hz : 0 < Z.card) :
    (Z.card : ℝ) * (6 * (K : ℝ)^2 * powerBudget n (ξ/4))^(rounds n) <
      ((n : ℝ)^(-(ξ/4)) * Fan.size n ξ)^(rounds n) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hd : 0 < powerBudget n (ξ / 4) :=
    Nat.floor_pos.mpr (Real.one_le_rpow hn' (by positivity))
  have hh := Fan.branch_gap (r := 6 * K^2) (by positivity) hd hz
    (rounds_large hn hz) (Fan.size_margin hn' hg)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hh

end Cerny.FastPair
