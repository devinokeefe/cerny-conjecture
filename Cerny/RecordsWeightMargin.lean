module

public import Cerny.RecordsWeightFinite

/-! # G. Numerical margins for the floor and the tested words. -/

@[expose] public section
noncomputable section

namespace Cerny.Weight

open Stat Diffuse Rowan

universe u

variable {n k T H B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z : Finset (Fin n)} {G F : Draw ι} {ρ c M E : ℝ}
    {a w : List ι} {p : Fin n → ℝ}

variable {J m : ℕ} {γ α s b t ℓ z : ℝ}

open Real

theorem shrink {N : ℝ} (hn : 1 < N) (hm : 1 < s * m) : (N^(-s))^m * N < 1 := by
  have hp := zero_lt_one.trans hn
  rw [← rpow_mul_natCast hp.le, ← rpow_add_one hp.ne']
  exact rpow_lt_one_of_one_lt_of_neg hn (by linarith only [hm])

theorem side {N y : ℝ} (hn : 0 < N) (hy : 0 < y) (hly : α*N ≤ y)
    (hy' : y ≤ N) (hfloor : 2*((m:ℝ)+7) / α ≤ N^s) (hα : 0 < α)
    (hd : (d:ℝ) ≤ N^(1-2*s)) (hr : N*ρ ≤ N^(1-2*s)) (hr' : 0 ≤ ρ) :
    2 * (ρ + (2 * d + (((m + 4) * d : ℕ) : ℝ)) / y) ≤ N^(-s) := by
  have ht := (div_le_iff₀ hα).mp hfloor
  apply le_of_mul_le_mul_right _ hy
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ hy.ne']
  push_cast
  calc
    _ ≤ 2 * ((m:ℝ)+7) * N^(1-2*s) := by
      have hd' := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)
      linarith only [hr, hd, hd',mul_le_mul_of_nonneg_left hy' hr']
    _ ≤ N^s * α * N^(1-2*s) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = N^(-s)*(α*N) := by
      rw [mul_right_comm, ← rpow_add hn, show s + (1 - 2*s) = -s+1 by ring, rpow_add_one hn.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hly (by positivity)

theorem absorb {N x y : ℝ} (hn : 0 < N) (hh : x ≤ N^s) :
    x * N^(y-s) ≤ N^y := by
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ N^(y-s))).trans_eq ?_
  rw [← rpow_add hn, show s + (y-s) = y by ring]

theorem controls {N : ℝ} (hn : 1 ≤ N) (hJ : 1 ≤ J) (hγ : 2*s ≤ γ)
    (hs : 2*s < 1) (hℓ : t + 2*s ≤ ℓ) (hzt : t + z + s ≤ ℓ)
    (hz : z + s ≤ 1) (hb : b ≤ t)
    (hL : (w.length:ℝ) ≤ N^(ℓ-2*s))
    (hB : (B:ℝ) ≤ N^b) (hT : (T:ℝ) ≤ 2*N^t)
    (hd : (d:ℝ) ≤ N^(1-γ))
    (hM : (m:ℝ)+4 ≤ N^s) (hC : 14 * penalty k (radius J) ≤ N^s)
    (hE : 32 * (J:ℝ) * (m+4:ℝ) ≤ N^s) :
    (d:ℝ) ≤ N^(1-2*s) ∧
    N * N^(-12:ℝ) ≤ N^(1-2*s) ∧
    (↑((m+4)*d) : ℝ) ≤ N^(1-s) ∧
    penalty k (radius J) * (2*d + 4*(N^(1-ℓ)*w.length + N^(1-ℓ)*B + N*N^(-12:ℝ))) ≤
      N^(1-s) ∧
    32 * (J:ℝ) * (N^(1-ℓ)*(T + (↑((m+1)*B):ℝ)) + N*N^(-12:ℝ)) ≤ N^(1-z) := by
  have hp := zero_lt_one.trans_le hn
  have hbudget := hB.trans (rpow_le_rpow_of_exponent_le hn hb)
  have hd' := hd.trans (rpow_le_rpow_of_exponent_le hn
    (show 1-γ ≤ 1-2*s by linarith only [hγ]))
  have hρ {a : ℝ} (ha : 0 ≤ a) : N * N^(-12:ℝ) ≤ N^a := by
    rw [mul_comm, ← rpow_add_one hp.ne']
    exact rpow_le_rpow_of_exponent_le hn (by linarith only [ha])
  have hρ' := hρ (show 0 ≤ 1-2*s by linarith only [hs])
  have hprice {x a d : ℝ} (hx : x ≤ N^a) (hda : a + d ≤ ℓ) :
      N^(1-ℓ)*x ≤ N^(1-d) := by
    apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ N^(1-ℓ))).trans
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hn (by linarith only [hda])
  refine ⟨hd',hρ',?_,?_,?_⟩
  · push_cast
    apply (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (m:ℝ)+4)).trans
    rw [show 1-2*s = 1-s-s by ring]
    exact absorb hp hM
  · have h₁ := hprice hL (show ℓ-2*s+2*s ≤ ℓ by linarith)
    have h₂ := hprice hbudget hℓ
    have h₃ := absorb (y:=1-s) hp hC
    rw [show 1-s-s = 1-2*s by ring, mul_assoc, mul_left_comm] at h₃
    refine le_trans ?_ h₃
    apply mul_le_mul_of_nonneg_left _ (penalty_pos k (radius_pos hJ)).le
    linarith only [h₁,h₂,hρ',hd']
  · have ht := show t + (z+s) ≤ ℓ by linarith only [hzt]
    have h₁ := hprice hbudget ht
    have h₂ := hprice (le_refl (N^t)) ht
    have h₃ := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ N^(1-ℓ))
    have h₄ := hρ (show 0 ≤ 1-(z+s) by linarith only [hz])
    have h₅ := absorb (y:=1-z) hp hE
    rw [show 1-z-s = 1-(z+s) by ring, mul_assoc (32*(J:ℝ))] at h₅
    refine le_trans ?_ h₅
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m)]

end Cerny.Weight

