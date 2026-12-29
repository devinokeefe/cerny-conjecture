module

public import Cerny.CaseALargeSupport

/-! # Crossing exponent two when there is no jump

The initial comparison has to come from the cheap mixer. The usual
quadratic comparison need not fit before the earlier chart.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Real Filter RankGrowth Stat Rowan
open scoped Topology

universe u

variable {n H m s L h : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {S : Sequence.{u}} {ξ : ℝ}

theorem crossing
    (hc : A.WordComparison L (1/2)) (hn : 2 ≤ (n:ℝ)) (hH : 0 < H)
    (hsmall : 64*(A.rankR s - A.rankR H) ≤ A.rankR H/2)
    (hs : s ≤ m) (hm : m ≤ h) (hh : h ≤ H)
    (ht : 2*(log n / log 2)*((s:ℝ)+L) ≤ m) :
    A.rankR m - A.rankR h ≤ 1 + 10*(n:ℝ)*h/H := by
  let U := A.rankR H / 2
  let D := A.rankR s - A.rankR H
  have hu : 0 < U := half_pos (A.rankR_pos H)
  have hd : 0 ≤ D := sub_nonneg.mpr (A.rankR_antitone (hs.trans (hm.trans hh)))
  obtain ⟨i,hi,hi'⟩ := logarithmic_index hn
  have htm : time L s i ≤ m := by
    have hl : time L s i ≤ 2 ^ i * (s+L) := by rw [time_formula]; omega
    refine hl.trans ((Nat.cast_le (α:=ℝ)).mp ?_)
    push_cast
    exact (mul_le_mul_of_nonneg_right hi (by positivity)).trans ht
  have hstep := hc.rank_iteration hH (U:=U) (D:=D) rfl rfl hsmall i h
    (htm.trans hm) hh
  have hd' : D ≤ n := by
    have hr := A.rankR_le_card s
    rw [Fintype.card_fin] at hr
    exact (sub_le_self _ (A.rankR_pos H).le).trans hr
  have hratio : 8*D/U ≤ 1/2 := by
    rw [div_le_iff₀ hu]
    change 64*D ≤ U at hsmall
    linarith only [hsmall,hu]
  have he : U/8 * (8*D/U)^(2^i) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      hratio (2^i)) (by positivity : 0 ≤ U/8)).trans ?_
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    have hi'' : (n:ℝ) ≤ (2:ℝ)^(2^i) := by exact_mod_cast hi'
    have hr := A.rankR_le_card H
    rw [Fintype.card_fin] at hr
    unfold U
    linarith only [hr,hi'',hn]
  refine (sub_le_sub (A.rankR_antitone htm) (le_refl (A.rankR h))).trans (hstep.trans
    (add_le_add he ?_))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by norm_num))
      (by positivity)) (by positivity)

end Cerny.Four
