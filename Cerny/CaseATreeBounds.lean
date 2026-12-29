module

public import Cerny.RecordsTripleCalibration
public import Cerny.ThreePulseInput
public import Cerny.KernelSeparated

/-! # Pre-two ratio three. Uniform scales for the first tree -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Filter Real

variable {n J K C R l N : ℕ} {a b γ d t z u c β y w r : ℝ}

theorem tree_budget (hn : 0 < (n:ℝ)) (h : (C:ℝ) ≤ (n:ℝ)^(b-a)) :
    C * powerBudget n a ≤ powerBudget n b := by
  apply Nat.le_floor
  rw [Nat.cast_mul]
  exact (mul_le_mul h (powerBudget_le _) (by positivity) (by positivity)).trans_eq
    (by rw [← rpow_add hn,sub_add_cancel])

theorem tree_candidates (hn : 0 < (n:ℝ))
    (hc : N ≤ (2*K+1)*n^(2*K))
    (hp : 5^J * ((2*K+1:ℕ):ℝ) + 1 ≤ (n:ℝ)^(γ*J-((2*K:ℕ):ℝ))) :
    (5*(n:ℝ)^(-γ))^J * N < 1 := by
  have hh : (5:ℝ)^J * ((2*K+1:ℕ):ℝ) < (n:ℝ)^(γ*J-((2*K:ℕ):ℝ)) :=
    lt_of_lt_of_le (lt_add_one _) hp
  calc
    _ ≤ (5*(n:ℝ)^(-γ))^J * (((2*K+1:ℕ):ℝ)*(n:ℝ)^(2*K)) := by
      gcongr
      exact_mod_cast hc
    _ = 5^J * ((2*K+1:ℕ):ℝ) * ((n:ℝ)^(-γ*J) * (n:ℝ)^(((2*K:ℕ):ℝ))) := by
      rw [mul_pow, rpow_mul_natCast hn.le, rpow_natCast]
      ring
    _ < (n:ℝ)^(γ*J-((2*K:ℕ):ℝ)) * ((n:ℝ)^(-γ*J) * (n:ℝ)^(((2*K:ℕ):ℝ))) :=
      mul_lt_mul_of_pos_right hh (by positivity)
    _ = 1 := by
      rw [← rpow_add hn, ← rpow_add hn, show γ*J-((2*K:ℕ):ℝ) + (-γ*J+((2*K:ℕ):ℝ))
        = 0 by ring, rpow_zero]

theorem tree_bill (hn : 1 ≤ (n:ℝ)) (hc : 0 < c) (hd : 0 < d)
    (hl : l ≤ powerBudget n z) (hβ : 0 ≤ β) (hR : R ≤ powerBudget n β)
    (hY : 50*c*n ≤ y) (hw : w ≤ c/d*n)
    (hp : 100*(1+2*(C:ℝ))/c ≤ (n:ℝ)^(u-z)) (hs : 1/c ≤ (n:ℝ)^(γ-β))
    (hall : y/3 ≤ c*n/3 + 100*(1+2*(C:ℝ))*l*(n:ℝ)^(1-u)
      + n*(3*(n:ℝ)^(-γ) + 2*R*(n:ℝ)^(-γ)) + d*w + r) :
    c*n ≤ r := by
  have hn' := zero_lt_one.trans_le hn
  have h₁ : 100*(1+2*(C:ℝ))*l*(n:ℝ)^(1-u) ≤ c*n := calc
    _ ≤ ((n:ℝ)^(u-z)*c)*(n:ℝ)^z*(n:ℝ)^(1-u) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul ((div_le_iff₀ hc).mp hp)
          ((Nat.cast_le.mpr hl).trans (powerBudget_le _)) (by positivity) (by positivity))
        (by positivity)
    _ = c*n := by
      rw [mul_comm _ c, mul_assoc, mul_assoc, ← rpow_add hn', ← rpow_add hn',
        show u-z+(z+(1-u)) = 1 by ring, rpow_one]
  have h₂ : (n:ℝ)^β*(n:ℝ)^(-γ) ≤ c := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hs)
      (show 0 ≤ (n:ℝ)^β*(n:ℝ)^(-γ) by positivity)
    rw [← rpow_add hn']
    rwa [one_mul, mul_comm _ c, mul_assoc, ← rpow_add hn', ← rpow_add hn',
      show γ-β+(β + -γ) = 0 by ring, rpow_zero, mul_one] at hh
  have h₃ := (le_mul_of_one_le_left (rpow_pos_of_pos hn' (-γ)).le (one_le_rpow hn hβ)).trans h₂
  have h₄ := (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hR).trans (powerBudget_le _))
    (rpow_pos_of_pos hn' (-γ)).le).trans h₂
  have h₅ : d*w ≤ c*n := (mul_le_mul_of_nonneg_left hw hd.le).trans_eq (by
    rw [← mul_assoc,mul_div_cancel₀ _ hd.ne'])
  linarith only [hall,hY,h₁,h₅,mul_le_mul_of_nonneg_left h₃ hn'.le,
    mul_le_mul_of_nonneg_left h₄ hn'.le, mul_pos hc hn']

end Cerny.Triple
