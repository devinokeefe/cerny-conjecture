module

public import Cerny.ChartEntropy

/-!
# Case B, Part 6.1. Entropy gain of a lazy insertion

Use a fair coin to decide whether to prepend an insertion. A lower bound
ε on the mean ℓ¹ separation gives entropy gain ε²/16 over a common
entropy floor. The same coin and insertion law may be used against every
prescribed prefix.
-/

@[expose] public section

noncomputable section

namespace Cerny.FiniteLaw

variable {σ Ω : Type*} [Fintype σ] [Fintype Ω]

def fairCoin : FiniteLaw Bool where
  wt _ := 1 / 2
  nonneg _ := by norm_num
  sum_eq_one := by norm_num

@[simp] theorem mean_fairCoin (f : Bool → ℝ) :
    fairCoin.mean f = (f true + f false) / 2 := by
  simp only [mean, fairCoin, Fintype.sum_bool]
  ring

def coinChoice (p : FiniteLaw σ) (P : Ω → FiniteLaw σ) (i : Bool × Ω) :=
  if i.1 then P i.2 else p

theorem lazy_entropy_gain (d : FiniteLaw Ω) (p : FiniteLaw σ) (P : Ω → FiniteLaw σ)
    {H ε : ℝ} (hε : 0 ≤ ε) (hp : H ≤ p.entropy) (hP : ∀ i, H ≤ (P i).entropy)
    (hgap : ε ≤ d.mean (fun i => p.lone (P i))) :
    H + ε ^ 2 / 16 ≤ ((fairCoin.prod d).mixture (coinChoice p P)).entropy := by
  let b := fairCoin.prod d
  let Q := coinChoice p P
  let m := b.mixture Q
  have hH : H ≤ b.mean (fun i => (Q i).entropy) := by
    apply b.le_mean
    intro i
    unfold Q coinChoice
    split
    · exact hP _
    exact hp
  have htri (i : Ω) : p.lone (P i) ≤ (P i).lone m + p.lone m := by
    rw [add_comm, (P i).lone_comm m]
    exact p.lone_triangle m (P i)
  have hm := hgap.trans (d.mean_mono htri)
  rw [mean_add, mean_const] at hm
  have hl : ε / 2 ≤ b.mean (fun i => (Q i).lone m) := by
    simp only [b, Q, coinChoice, mean_prod, mean_fairCoin, ite_true,
      Bool.false_eq_true, ite_false, mean_const]
    exact div_le_div_of_nonneg_right hm (by norm_num)
  have ht : H + ε ^ 2 / 16 ≤ m.entropy := by
    have hg := b.entropy_mixture_gain Q (ε / 4)
    have hmul := mul_le_mul_of_nonneg_left hl (show 0 ≤ ε / 4 by positivity)
    unfold m at *
    linarith only [hH, hg, hmul]
  exact ht

end Cerny.FiniteLaw
