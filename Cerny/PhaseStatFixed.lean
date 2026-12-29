module

public import Cerny.RecordsFixed
public import Cerny.PhaseStatPrice

/-!
# S2. Fixed statistical price with variable mixer cost

At a fixed denominator j+1 use the constant multiplier P = 40(j+1).
The error uses the actual comparison cost L₀, which need only be subcubic.
-/

@[expose] public section

namespace Cerny.Stat.Program.Optimal

open Cerny Cerny.RankGrowth

variable {ι : Type*} [Finite ι] {n : ℕ} {A : DFA ι (Fin n)} {R : Finset (Fin n)}
    {M : Program A R} {S : List (List ι)} {P : ℝ} {L₀ : ℕ}

theorem rank_le_states (M : Program A R) (a : ℕ) : M.game.r a ≤ (n : ℝ) :=
  (M.game.le_card a).trans (Nat.cast_le.mpr (by simpa using Finset.card_le_univ R))

/-- S2.22. A bound retaining the dependence on both m and k. -/
theorem fixed_length_bound (hcmp : M.game.Comparison L₀)
    (hw : M.Optimal (P / (n : ℝ) ^ 2) S) (hP : 1 ≤ P)
    {m H : ℕ} (hprice : 20 * (n : ℝ) ≤ P / (n : ℝ) ^ 2 * H)
    (hs : cubicBudget n m ≤ H)
    (hsmall : 64 * (M.game.r (cubicBudget n m) - M.game.r H) ≤ M.game.r H / 2)
    (k : ℕ) :
    ((charge M.b S) : ℝ) / (n : ℝ) ^ 3 ≤
      2 * (2 : ℝ) ^ k * (1 / ((m : ℝ) + 1) + (L₀ : ℝ) / (n : ℝ) ^ 3) + (1 / 2) ^ (2 ^ k) := by
  have hn : (0 : ℝ) < n := by
    have hn' := A.card_pos
    rw [Fintype.card_fin] at hn'
    exact_mod_cast hn'
  let s := cubicBudget n m
  let U := M.game.r H / 2
  let D := M.game.r s - M.game.r H
  let p := P / (n : ℝ) ^ 2
  let q : ℝ := (1 / 2) ^ (2 ^ k)
  have hP0 : 0 < P := by linarith
  have hp : 0 < p := by unfold p; positivity
  have hu : 0 < U := half_pos (M.game.pos H)
  have hd : 0 ≤ D := sub_nonneg.mpr (M.game.antitone hs)
  change 20 * (n : ℝ) ≤ p * H at hprice
  have hnh : 0 < H := by
    by_contra! h
    rw [show H = 0 by omega, Nat.cast_zero, mul_zero] at hprice
    linarith
  have hlen : charge M.b S ≤ H := by
    have hcard : (R.card : ℝ) ≤ n := Nat.cast_le.mpr (by simpa using Finset.card_le_univ R)
    apply (Nat.cast_le (α := ℝ)).mp
    exact le_of_mul_le_mul_left (hw.bound.trans (by linarith only [hn, hcard, hprice])) hp
  have hcap : M.game.r s ≤ (n : ℝ) := rank_le_states M s
  have hcap' : U ≤ (n : ℝ) := by
    have h1 : M.game.r H ≤ (n : ℝ) := rank_le_states M H
    unfold U
    linarith only [h1, hn]
  have hD : 20 * D ≤ p * H := by
    unfold D
    linarith only [hprice, hcap, M.game.pos H]
  have hb := hw.iterated_price hcmp hp.le hnh hlen (U := U) (D := D) rfl rfl hs hsmall hD k
  have hrat : 8 * D / U ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hu]
    change 64 * D ≤ U at hsmall
    linarith only [hsmall, hu]
  have hq : (8 * D / U) ^ (2 ^ k) ≤ q := pow_le_pow_left₀ (by positivity) hrat _
  have hU : U / 4 ≤ P * (n : ℝ) := by
    linarith only [hcap', hn, mul_le_mul_of_nonneg_right hP hn.le]
  have hq' := mul_le_mul hU hq (by positivity) (by positivity)
  have htime : (time L₀ s k : ℝ) ≤ (2 : ℝ) ^ k * ((s : ℝ) + L₀) := by
    have ht : time L₀ s k ≤ 2 ^ k * (s + L₀) := by rw [time_formula]; omega
    exact_mod_cast ht
  have hc' : p * (charge M.b S) ≤ p *
      (2 * (2 : ℝ) ^ k * ((s : ℝ) + L₀) + (n : ℝ) ^ 3 * q) := by
    have hp' : P * (n : ℝ) = p * (n : ℝ) ^ 3 := by
      unfold p
      field_simp
    rw [hp'] at hq'
    change p * (charge M.b S) ≤ 2 * p * time L₀ s k + U / 4 * (8 * D / U) ^ (2 ^ k) at hb
    linarith only [hb, hq', mul_le_mul_of_nonneg_left htime (show 0 ≤ 2 * p by positivity)]
  apply (div_le_div_of_nonneg_right (le_of_mul_le_mul_left hc' hp) (pow_nonneg hn.le 3)).trans
  have hdiv : ((s : ℝ) + L₀) / (n : ℝ) ^ 3 ≤
      1 / ((m : ℝ) + 1) + (L₀ : ℝ) / (n : ℝ) ^ 3 := by
    rw [add_div]
    apply add_le_add (cubicBudget_div_le hn m)
    exact le_rfl
  rw [add_div, mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 3 hn.ne')]
  exact add_le_add (mul_le_mul_of_nonneg_left hdiv (by positivity)) le_rfl

/-- The rank upper bound requires only a fixed comparison budget. -/
theorem fixed_rank_bound (hw : M.Optimal (P / (n : ℝ) ^ 2) S) (hP : 1 ≤ P)
    (m : ℕ) :
    M.rank S / n ≤ M.game.r (cubicBudget n m) / n + P * (1 / ((m : ℝ) + 1)) := by
  have hn : (0 : ℝ) < n := by
    have hn' := A.card_pos
    rw [Fintype.card_fin] at hn'
    exact_mod_cast hn'
  have hP0 : 0 < P := by linarith
  have hp : 0 ≤ P / (n : ℝ) ^ 2 := by positivity
  have hb := hw.compare hp (cubicBudget n m)
  have hh : M.rank S ≤ M.game.r (cubicBudget n m) +
      P / (n : ℝ) ^ 2 * cubicBudget n m :=
    (le_add_of_nonneg_right (mul_nonneg hp (Nat.cast_nonneg _))).trans hb
  apply (div_le_div_of_nonneg_right hh hn.le).trans
  rw [add_div]
  apply add_le_add le_rfl
  have hr := mul_le_mul_of_nonneg_left (cubicBudget_div_le hn m) hP0.le
  apply le_trans _ hr
  exact le_of_eq (by field_simp)

end Cerny.Stat.Program.Optimal
