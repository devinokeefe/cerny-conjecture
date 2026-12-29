module

public import Cerny.FourCrossing

/-! # Exponent margins for the comparison crossing two -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Real Filter RankGrowth Stat Rowan
open scoped Topology

universe u

variable {n H m s L h : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {S : Sequence.{u}} {ξ : ℝ}

theorem crossing_loss (hn : 2 ≤ (n:ℝ)) (hξ : 0 < ξ) (hu : 10*ξ ≤ 1)
    (hl : 21 ≤ (n:ℝ)^(4*ξ)) :
    1 + 10*(n:ℝ)*powerBudget n (2+10*ξ)/powerBudget n (2+20*ξ)
      ≤ (n:ℝ)^(1-6*ξ) := by
  have hn' : 1 ≤ (n:ℝ) := by linarith only [hn]
  have hn₀ := zero_lt_one.trans_le hn'
  let H := powerBudget n (2+20*ξ)
  have hh : 2 ≤ (n:ℝ)^(2+20*ξ) := by
    have h := rpow_le_rpow_of_exponent_le hn' (show 1 ≤ 2+20*ξ by linarith only [hξ])
    rw [rpow_one] at h
    exact hn.trans h
  have hd : (n:ℝ)^(2+20*ξ) ≤ 2*(H:ℝ) := by
    have he : (n:ℝ)^(2+20*ξ) < (H:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh,he]
  have he : (n:ℝ)*powerBudget n (2+10*ξ) / H ≤ 2*(n:ℝ)^(1-10*ξ) := by
    rw [div_le_iff₀ (by linarith only [hh,hd] : 0 < (H:ℝ))]
    refine (mul_le_mul_of_nonneg_left (powerBudget_le _) hn₀.le).trans ?_
    have ht := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (n:ℝ)^(1-10*ξ))
    rw [← rpow_add hn₀,show 1-10*ξ+(2+20*ξ)=1+(2+10*ξ) by ring,
      rpow_add hn₀,rpow_one] at ht
    linarith only [ht]
  have hb := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (n:ℝ)^(1-10*ξ))
  rw [← rpow_add hn₀,show 4*ξ+(1-10*ξ)=1-6*ξ by ring] at hb
  have hw := one_le_rpow hn' (sub_nonneg.mpr hu)
  rw [mul_assoc, mul_div_assoc]
  unfold H at he
  linarith only [he,hb,hw]

theorem crossing_time (hn : 2 ≤ (n:ℝ)) (hu : 20*ξ ≤ 1)
    (hl : (L:ℝ) ≤ (n:ℝ)^(2-30*ξ))
    (hx : 8*(log n / log 2) ≤ (n:ℝ)^(10*ξ)) :
    2*(log n / log 2)*((powerBudget n (2-30*ξ):ℝ)+L) ≤ powerBudget n (2-20*ξ) := by
  have hn' : 1 ≤ (n:ℝ) := by linarith only [hn]
  have hn₀ := zero_lt_one.trans_le hn'
  have hh : 2 ≤ (n:ℝ)^(2-20*ξ) := by
    have h := rpow_le_rpow_of_exponent_le hn' (show 1 ≤ 2-20*ξ by linarith only [hu])
    rw [rpow_one] at h
    exact hn.trans h
  have he : (n:ℝ)^(2-20*ξ) < (powerBudget n (2-20*ξ):ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : (powerBudget n (2-30*ξ):ℝ)+L ≤ 2*(n:ℝ)^(2-30*ξ) := by
    linarith only [powerBudget_le (n:=n) (2-30*ξ),hl]
  have ht := mul_le_mul hx hs (by positivity)
    (by positivity : 0 ≤ (n:ℝ)^(10*ξ))
  rw [mul_left_comm ((n:ℝ)^(10*ξ)) 2,← rpow_add hn₀,show 10*ξ+(2-30*ξ)=2-20*ξ by ring] at ht
  linarith only [ht,he,hh]

theorem cross_powers (hn : 2 ≤ (n:ℝ)) (hξ : 0 < ξ) (hu : 20*ξ ≤ 1)
    (hc : A.WordComparison L (1/2)) (hl : (L:ℝ) ≤ (n:ℝ)^(2-30*ξ))
    (hx : 8*(log n / log 2) ≤ (n:ℝ)^(10*ξ))
    (hb : 21 ≤ (n:ℝ)^(4*ξ))
    (hs : 64*(A.rankR (powerBudget n (2-30*ξ)) - A.rankR (powerBudget n (2+20*ξ))) ≤
      A.rankR (powerBudget n (2+20*ξ))/2) :
    A.rankR (powerBudget n (2-20*ξ)) - A.rankR (powerBudget n (2+10*ξ)) ≤
      (n:ℝ)^(1-6*ξ) := by
  have hn' : 1 ≤ (n:ℝ) := by linarith only [hn]
  have hH : 0 < powerBudget n (2+20*ξ) := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_rpow hn' (by positivity)
  exact (crossing hc hn hH hs (powerBudget_mono hn' (by linarith only [hξ]))
    (powerBudget_mono hn' (by linarith only [hξ])) (powerBudget_mono hn' (by linarith only [hξ]))
    (crossing_time hn hu hl hx)).trans
    (crossing_loss hn hξ (by linarith only [hu,hξ]) hb)

end Cerny.Four
