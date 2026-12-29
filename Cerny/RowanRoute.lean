module

public import Cerny.RowanFinite
public import Cerny.RecordsStopObservation

/-!
# Rowan (1)–(8). Substituting the physical route and price
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Stat

universe u

variable {n B d L t k K : ℕ} {α p r b ρ : ℝ}

/-- A fixed number t of mixer blocks removes all uncovered outputs.
The same t can then be used as the number of threshold improvements. -/
def multiplier (t : ℕ) := 2 * ((t : ℝ) + 7)

theorem multiplier_pos (t : ℕ) : 0 < multiplier t := by unfold multiplier; positivity

theorem route_blocks {m : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hd : d*r ≤ m) (hρ : ρ*r ≤ 1)
    (hpow : (n:ℝ)^2 < r^t) (hconst : multiplier t ^ t ≤ n) :
    2 * (ρ + (2 * d + (((t+4)*d : ℕ) : ℝ)) / m) ≤ multiplier t/r ∧
      (multiplier t/r)^t * n < 1 := by
  constructor
  · have hd' : (d : ℝ)/m ≤ 1/r := by
      rw [div_le_div_iff₀ hm hr, one_mul]
      exact hd
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have ht : 0 ≤ (t:ℝ) + 6 := by positivity
    have hρ' := (le_div_iff₀ hr).mpr hρ
    calc
      _ = 2 * (ρ + ((t:ℝ)+6) * (d/m)) := by ring
      _ ≤ 2 * (1/r + ((t:ℝ)+6) * (1/r)) := by gcongr
      _ = multiplier t/r := by unfold multiplier; ring
  · rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg _))
      (by rw [← sq]; exact hpow)

theorem route_prices (hk : 1 ≤ k) (q : Limits n L α (32*k) r)
    (hbig : (k+2 : ℝ) * (t+1) ≤ r)
    (hρ : 0 ≤ ρ) (h : ρ * (n:ℝ)^4 ≤ 1)
    (hb : |b - (k:ℝ)| ≤ 1/10) (hp : 0 ≤ p)
    (hB : p * B * r^9 ≤ 1) (hL : p * L * (k+2 : ℝ) ≤ 1) :
    Prices n ((t+1)*B) L ((1+b)*p) (n*ρ) r := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  have h₀ : 0 ≤ 1 + b := by linarith only [hk', hl]
  have h₁ : 1 + b ≤ k+2 := by linarith only [hu]
  have hr := q.pos
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · calc
      _ = ρ * (n:ℝ)^2 := by ring
      _ ≤ ρ * (n:ℝ)^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q.nonempty (by decide)) hρ
      _ ≤ 1 := h
  · rw [mul_assoc (1+b), mul_comm (1+b)]
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ p * L)).trans hL
  · rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = (1+b)*(t+1) * (p * B * r^8) := by ring
      _ ≤ r * (p * B * r^8) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ t+1)).trans hbig)
        (by positivity)
      _ = p * B * r^9 := by ring
      _ ≤ 1 := hB

end Cerny.Rowan
