module

public import Cerny.RecordsStopScale

/-!
# Subquadratic mixing. Paying for the entropy code
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

namespace Scale

variable {r d : ℝ} (s : Scale n r)
include s

theorem probe_error :
    16*n*cutoff r*(1/r^26)/(batches n r 8:ℝ) ≤ 16/r^8 := by
  have hn := s.np
  have hp := s.rp
  calc
    _ ≤ (16*n*r^9*(1/r^26))/((n:ℝ)/r^9) :=
      le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (s.lower 8 (by decide)))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (s.ceil 8) (by positivity)) (by positivity))
          (by positivity))
    _ = 16/r^8 := by field_simp

theorem hamming_error (hd : d ≤ (n:ℝ)/r^40) :
    n*(16*n*cutoff r*(1/r^26)/(batches n r 8:ℝ)) + (n/(cutoff r:ℝ) + d) ≤
      18*((n:ℝ)/r^8) := by
  have hn := s.np
  have hp := s.rp
  have h₁ := mul_le_mul_of_nonneg_left s.probe_error hn.le
  have h₂ : (n:ℝ)/cutoff r ≤ n/r^8 :=
    div_le_div_of_nonneg_left hn.le (by positivity) (Nat.le_ceil _)
  have h₃ := hd.trans (div_le_div_of_nonneg_left hn.le (by positivity)
    (pow_le_pow_right₀ s.r1 (by decide : 8 ≤ 40)))
  rw [show (n:ℝ)*(16/r^8) = 16*(n/r^8) by ring] at h₁
  linarith only [h₁,h₂,h₃]

theorem fit {q : ℝ} (hq : q ≤ (n:ℝ)/r^40) (hd : d ≤ (n:ℝ)/r^40) :
    probes r * q + 2 + 4 *
      (n*(16*n*cutoff r*(1/r^26)/(batches n r 8:ℝ)) + (n/(cutoff r:ℝ) + d)) *
        Real.log (n+1 : ℝ) <
      batches n r 2 * ((1/r)^2/16) := by
  have hn := s.np
  have hp := s.rp
  have ht : 1 ≤ (n:ℝ)/r^7 :=
    (one_le_div (by positivity)).mpr
      ((pow_le_pow_right₀ s.r1 (by decide : 7 ≤ 50)).trans s.mass)
  have h₁ : probes r * q ≤ (n:ℝ)/r^7 := by
    refine (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans ?_
    calc
      _ ≤ r^29 * ((n:ℝ)/r^40) :=
        mul_le_mul_of_nonneg_right (s.ceil 28) (by positivity)
      _ = (n:ℝ)/r^11 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hn.le (by positivity)
        (pow_le_pow_right₀ s.r1 (by decide))
  have hlog : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith only [hn])
  have h₂ := mul_le_mul
    (mul_le_mul_of_nonneg_left (s.hamming_error hd) (by norm_num : (0:ℝ) ≤ 4))
    s.log hlog (by positivity)
  have h₃ : 4 * (18 * ((n:ℝ)/r^8)) * r = 72 * ((n:ℝ)/r^7) := by field_simp; norm_num
  have h₄ : 75*((n:ℝ)/r^7) < ((n:ℝ)/r^3) * ((1/r)^2/16) := by
    field_simp
    nlinarith only [s.big]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
    (s.lower 2 (by decide)) (show 0 ≤ (1/r)^2/16 by positivity))
  linarith only [ht,h₁,h₂,h₃,h₄]

end Scale

end Cerny.Short
