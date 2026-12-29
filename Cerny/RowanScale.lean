module

public import Cerny.RowanCost

/-!
# Rowan (8). A polynomial improvement between fixed levels
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Real

/-- Only a logarithm and a lower bound on the cap enter the scalar
estimate. The physical word lengths have already been charged. -/
structure Scale (n N : ℕ) (r : ℝ) : Prop where
  base : 10 ≤ r
  nonempty : 1 ≤ (n : ℝ)
  logarithm : log (n+1 : ℝ) ≤ r
  cap : n * r^3 ≤ (N : ℝ)

namespace Scale

variable {n N : ℕ} {r : ℝ} (q : Scale n N r)

include q

theorem pos : 0 < r := by linarith only [q.base]

theorem log_upper : log n ≤ r :=
  (log_le_log (zero_lt_one.trans_le q.nonempty) (by simp)).trans q.logarithm

theorem cap_pos : 0 < (N : ℝ) :=
  lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le q.nonempty) (pow_pos q.pos 3)) q.cap

theorem cap_charge {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) (h : y ≤ r*x) :
    r * (y/N * (n * log (n+1 : ℝ))) ≤ x := by
  have hr := q.pos
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ q.cap_pos]
  calc
    _ ≤ r * (r*x * (n * r)) := by
      have hlog : 0 ≤ log (n+1 : ℝ) := log_nonneg (by simp)
      gcongr
      exact q.logarithm
    _ = x * (n * r^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left q.cap hx

theorem excess_charge {x y p σ : ℝ} (hx : r^4 ≤ x) (hy : 0 ≤ y)
    (hp : 0 ≤ p) (hs : 0 ≤ σ) (hs' : σ ≤ 1) (hprice : p*r^3 ≤ 1)
    (h : y ≤ r*x) :
    r * (2 * log n * (p*(1+y) + σ) + 1) ≤ 7*x := by
  have hr := q.pos
  have hr₁ : 1 ≤ r := by linarith only [q.base]
  have hx₁ := (one_le_pow₀ hr₁ (n := 4)).trans hx
  have hx₂ := (pow_le_pow_right₀ hr₁ (show 2 ≤ 4 by decide)).trans hx
  have hxr : r ≤ x := by simpa only [pow_one] using
    (pow_le_pow_right₀ hr₁ (show 1 ≤ 4 by decide)).trans hx
  have hpr : p*r^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ (by decide : 2 ≤ 3)) hp).trans hprice
  have hx₀ := zero_le_one.trans hx₁
  have hpy : p*r^2*y ≤ x := calc
    _ ≤ p*r^2*(r*x) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (p*r^3)*x := by ring
    _ ≤ x := mul_le_of_le_one_left hx₀ hprice
  calc
    _ ≤ r * (2 * r * (p*(1+y) + σ) + 1) := by
      gcongr
      exact q.log_upper
    _ ≤ _ := by linarith only [hpy, hpr, hx₁, hxr, hx₂,
      mul_le_of_le_one_right (sq_nonneg r) hs']

/-- If the entropy cost is small in the indicated three units, the two
stopping times must differ by more than a factor r. -/
theorem growth {x y p σ L₀ L₁ gain : ℝ}
    (hx : r^4 ≤ x) (hy : 0 ≤ y)
    (hp : 0 ≤ p) (hs : 0 ≤ σ) (hs' : σ ≤ 1) (hprice : p*r^3 ≤ 1)
    (hL : L₀ ≤ r^3) (hL' : L₁*r^2 ≤ 1) (h₁ : 0 ≤ L₁)
    (hg : 100 ≤ r * gain)
    (h : gain * (3/4 * x - (1 + 4*log (n+1 : ℝ))) ≤
      (L₀ + L₁ * y) + (log 2 + y / N * (n * log (n+1 : ℝ))) +
        (2 * log n * (p * (1+y) + σ) + 1)) :
    r*x < y := by
  by_contra! hle
  have hr := q.pos
  have hb := q.base
  have hxr : 100*r ≤ x := calc
    _ ≤ r^2 * r := mul_le_mul_of_nonneg_right (by nlinarith only [hb]) hr.le
    _ = r^3 := by ring
    _ ≤ _ := (pow_le_pow_right₀ (by linarith : 1 ≤ r) (show 3 ≤ 4 by decide)).trans hx
  have hx₀ : 0 < x := by linarith only [hxr, hr]
  have h₀ : r*L₀ ≤ x := calc
    _ ≤ r*r^3 := mul_le_mul_of_nonneg_left hL hr.le
    _ = r^4 := by ring
    _ ≤ x := hx
  have h₁' : r * (L₁*y) ≤ x := calc
    _ ≤ r * (L₁*(r*x)) := by gcongr
    _ = L₁*r^2*x := by ring
    _ ≤ x := mul_le_of_le_one_left hx₀.le hL'
  have h₂ : r * log 2 ≤ x := mul_le_of_le_one_right hr.le
    (show log 2 ≤ 1 by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    |>.trans (by linarith only [hr, hxr])
  have hl : 50*x ≤ r*(gain*(3/4*x - (1 + 4*log (n+1 : ℝ)))) := calc
    _ = 100*(x/2) := by ring
    _ ≤ (r*gain)*(3/4*x - (1 + 4*log (n+1 : ℝ))) :=
      mul_le_mul hg (by linarith only [q.logarithm, hb, hxr]) (by positivity)
        (by linarith only [hg])
    _ = _ := by ring
  linarith only [hx₀, hl, h₀, h₁', h₂, mul_le_mul_of_nonneg_left h hr.le,
    q.cap_charge hx₀.le hy hle, q.excess_charge hx hy hp hs hs' hprice hle]

end Scale
end Cerny.Rowan
