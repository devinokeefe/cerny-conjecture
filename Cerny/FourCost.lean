module

public import Cerny.FourMargin
public import Cerny.KernelPreTwo

/-! # Ratio four. The cost of a single price on the last interval -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan Diffuse
open scoped Classical

universe u

variable {n H M : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z R T T' : Finset (Fin n)} {w v g t a D : List ι}
    {x y z q q' : Fin n} {U V : Draw ι} {c : ℝ}
    {S : Sequence.{u}} {p ρ α η : ℝ}

open Real

theorem cost_length {Q : ℝ} {L : ℕ}
    (hn : 0 < (n:ℝ)) (hl : (L:ℝ)/(n:ℝ)^Q ≤ α/32000) :
    (n:ℝ)^(1-Q) * L ≤ α/32000*n := by
  rw [rpow_sub hn,rpow_one,div_mul_eq_mul_div,mul_comm _ (L:ℝ),
    mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hl hn.le

theorem cost_power {a Q c : ℝ} {L : ℕ}
    (hn : 0 < (n:ℝ)) (hc : 0 < c) (hl : (L:ℝ) ≤ (n:ℝ)^a)
    (hb : 1/c ≤ (n:ℝ)^(Q-a)) :
    (L:ℝ)/(n:ℝ)^Q ≤ c := by
  refine (div_le_div_of_nonneg_right hl (by positivity)).trans ?_
  rw [← rpow_sub hn,show a-Q=-(Q-a) by ring,rpow_neg hn.le,← one_div]
  rw [div_le_iff₀ (by positivity)]
  exact (div_le_iff₀ hc).mp hb |>.trans_eq (mul_comm _ _)

theorem cost_horizon {Q : ℝ}
    (hn : 0 < (n:ℝ)) (hb : 1000000 ≤ (n:ℝ)^(Q-(3-η))) :
    (n:ℝ)^(1-Q)*powerBudget n (2-η) ≤ 1/1000000 := by
  refine (mul_le_mul_of_nonneg_left (powerBudget_le _) (by positivity)).trans ?_
  rw [← rpow_add hn,show 1-Q+(2-η)=-(Q-(3-η)) by ring,rpow_neg hn.le,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hb

theorem cost_size (ha : 0 < α) (hM : 1000/α < (M:ℝ)) :
    0 < M ∧ (n:ℝ)/M ≤ α/1000*n := by
  have hm : 0 < (M:ℝ) := lt_trans (by positivity) hM
  refine ⟨Nat.cast_pos.mp hm,?_⟩
  have h : 1/(M:ℝ) ≤ α/1000 := by
    rw [div_le_div_iff₀ hm (by norm_num)]
    linarith only [(div_lt_iff₀ ha).mp hM]
  simpa only [div_mul_eq_mul_div,one_mul] using
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)

end Cerny.Four
