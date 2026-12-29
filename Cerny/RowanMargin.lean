module

public import Cerny.RowanPhysical

/-!
# Rowan (3). A margin for the retained tests on a dense priced image
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

variable {n B L k K t : ℕ} {ι : Type*} {β τ p r ρ : ℝ}

theorem price_margin (w : List ι) (m : ℕ)
    (hK : 1/(K:ℝ) ≤ β/4)
    (hsmall : (96*k + 14 : ℝ) * τ ≤ β/2) (hbase : 1 ≤ τ*n)
    (hm : β*n ≤ m) (hmix : (n:ℝ)*ρ ≤ 1)
    (hB : p*B ≤ 1) (hL : p*L ≤ 1) (hw : p*w.length ≤ τ*n) :
    Margin n B L k K (β/4) p (n*ρ) w m := by
  let E := 4 * (p * w.length + p * B + n*ρ)
  have hE : E ≤ 12*τ*n := by unfold E; linarith only [hw, hB, hmix, hbase]
  have hdiv : E / radius k ≤ (8*k)*(12*τ*n) := by
    unfold radius
    rw [div_div_eq_mul_div, div_one, mul_comm]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have hK' : (n:ℝ)/K ≤ (β/4)*n := by
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using
      mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg n)
  change β/4*n + (n:ℝ)/K + E/radius k + E + p*((L:ℝ)+B) ≤ _
  linarith only [hm, hK', hdiv, hE, hB, hL, hbase,
    mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg n)]

theorem physical_lower {m l : ℕ} (hk : 1 ≤ k) (hl : 0 < (l:ℝ))
    (hm : β*n ≤ l) (hb : |(m:ℝ)/l - k| ≤ 1/10) :
    β*n/2 ≤ (m:ℝ) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hb' : 1/2 ≤ (m:ℝ)/l := by linarith only [hk', (abs_le.mp hb).1]
  linarith only [hm, (le_div_iff₀ hl).mp hb']

theorem excess_exception {W τ₀ : ℝ} {m d : ℕ} (hpos : 0 < τ₀)
    (hsmall : (12+2*((t:ℝ)+1))*τ ≤ τ₀*β/2)
    (hm : β*n/2 ≤ (m:ℝ)) (hW : W ≤ τ*n)
    (hd : (d:ℝ) ≤ τ*n)
    (hx : τ₀ * m < 2*W + r + 2*(((t+1)*d : ℕ):ℝ)) :
    10*τ*n < r := by
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hx
  have h := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ (t:ℝ)+1 by positivity)
  linarith only [hx, h, hW, mul_le_mul_of_nonneg_left hm hpos.le,
    mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg n)]

end Cerny.Rowan
