module

public import Cerny.RecordsGrid
public import Cerny.RecordsComparison

/-!
# S1. One iteration and the choice of consecutive cuts

The error in the product iteration is bounded by one rank. A
telescoping argument finds a pair of adjacent cuts whose residual
losses to H are comparable. The argument uses no assertion about
the rank profile at exponent two.
-/

@[expose] public section

noncomputable section

namespace Cerny.RankGrowth

universe u

variable {n k i H t T a : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {s : ℕ → ℕ} {R : ℝ}

theorem rankR_le (A : DFA ι (Fin n)) (t : ℕ) : A.rankR t ≤ n := by
  simpa only [Fintype.card_fin] using A.rankR_le_card t

theorem rank_iteration_one (hc : A.StronglyConnected)
    (hH : 0 < H) (hi : n ≤ 2 ^ (2 ^ i))
    (hsmall : 64 * (A.rankR a - A.rankR H) ≤ A.rankR H / 2)
    (htime : time (n ^ 2) a i ≤ T) (hT : T ≤ t) (ht : t ≤ H) :
    A.rankR T - A.rankR t ≤ 1 + 10 * (A.rankR a - A.rankR H) * t / H := by
  let U := A.rankR H / 2
  let D := A.rankR a - A.rankR H
  have hu : 0 < U := half_pos (A.rankR_pos H)
  have ha := (le_time _ _ i).trans (htime.trans (hT.trans ht))
  have hd : 0 ≤ D := sub_nonneg.mpr (A.rankR_antitone ha)
  have hcomp : A.WordComparison (n ^ 2) (1 / 2) := by
    simpa only [Fintype.card_fin] using hc.quadratic_comparison
  have hb := hcomp.rank_iteration (U := U) (D := D) hH rfl rfl hsmall
    i t (htime.trans hT) ht
  apply (sub_le_sub (A.rankR_antitone htime) (le_refl (A.rankR t))).trans
  apply hb.trans
  apply add_le_add _ le_rfl
  have hratio : 8 * D / U ≤ 1 / 2 := by
    rw [div_le_iff₀ hu]
    change 64 * D ≤ U at hsmall
    linarith only [hsmall, hu]
  have hpow := pow_le_pow_left₀ (by positivity) hratio (2 ^ i)
  apply (mul_le_mul_of_nonneg_left hpow (show 0 ≤ U / 8 by positivity)).trans
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul]
  have hi' : (n : ℝ) ≤ (2 : ℝ) ^ (2 ^ i) := by exact_mod_cast hi
  unfold U
  linarith only [hi', A.rankR_pos H, rankR_le A H]

namespace Grid

variable (z : Grid A s k i H R)

include z

theorem monotone {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) : s a ≤ s b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have hm := Nat.le_mul_of_pos_left (s j + n ^ 2) (show 0 < 2 ^ i by positivity)
    exact (ih (by omega)).trans ((Nat.le_add_right _ _).trans (hm.trans (z.spacing j hb)))

theorem pos : 0 < H := by
  by_contra! h
  have ht := A.rankR_antitone (show H ≤ s k by omega)
  linarith only [z.lower, ht]

theorem room_at {t : ℕ} (ht : t ≤ s k) :
    200 * R * ((2 ^ i * (t + n ^ 2) : ℕ) : ℝ) ≤ H := by
  have hr := zero_le_one.trans z.ratio
  refine le_trans ?_ z.room
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add_right ht _))) (by positivity)

theorem carrier {t : ℕ} (ht : t ≤ s k) : 2 ^ i * (t + n ^ 2) ≤ H := by
  have h := (le_mul_of_one_le_left
    (Nat.cast_nonneg (α := ℝ) (2 ^ i * (t + n ^ 2)))
    (show 1 ≤ 200 * R by linarith only [z.ratio])).trans (z.room_at ht)
  exact_mod_cast h

theorem spacing_time {j : ℕ} (hj : j < k) : time (n ^ 2) (s j) i ≤ s (j+1) := by
  rw [time_formula]
  exact (Nat.sub_le _ _).trans (z.spacing j hj)

theorem gap {t : ℕ} (ht : t ≤ s k) : 20 ≤ A.rankR t - A.rankR H :=
  z.lower.trans (sub_le_sub (A.rankR_antitone ht) le_rfl)

theorem cut :
    ∃ j : ℕ, j < k ∧ A.rankR (s j) - A.rankR H ≤ R * (A.rankR (s (j+1)) - A.rankR H) := by
  by_contra! h
  have hr := zero_le_one.trans z.ratio
  have htel (j : ℕ) (hj : j ≤ k) :
      R ^ j * (A.rankR (s j) - A.rankR H) ≤ A.rankR (s 0) - A.rankR H := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (h j hj).le (pow_nonneg hr _)).trans (ih (by omega))
  have hbig := mul_le_mul_of_nonneg_left z.lower (pow_nonneg hr k)
  linarith only [hbig, htel k le_rfl, rankR_le A 0, rankR_le A (s 0), A.rankR_pos H,
    z.steps, Nat.cast_nonneg n (α := ℝ)]

end Grid

end Cerny.RankGrowth
