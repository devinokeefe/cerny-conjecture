module

public import Cerny.RecordsStopPrice
public import Cerny.RecordsStopPlateau

/-!
# The pre-two chart. A power saving for the first route
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}


open Filter
open scoped Topology

variable {S : Sequence.{u}} {P : S.RankProfile} {p t x : ℝ}

variable {a : (i : ℕ) → List (S.Letter i)} {ξ : ℝ}

theorem cheap_draw {v : List ι} (hn : 1 ≤ (n:ℝ))
    (hm : HasMixer A B ρ) (hv : v.length ≤ B)
    (hB : (↑(2*B):ℝ) ≤ (n:ℝ)^(2-10*ξ))
    (hp : A.PriceMinimizer ((n:ℝ)^(1-(2-4*ξ))) v) :
    ∃ G : Draw ι, Route A (A.fullImage v) G (2*B) (powerBudget n (1-6*ξ)) ρ := by
  obtain ⟨Ω,hΩ,e,W,hl,he⟩ := hm
  have hgo (i : Ω) : (W i ++ v).length ≤ 2*B := by
    rw [List.length_append]
    have := hl i
    omega
  refine ⟨⟨Ω,hΩ,e,fun i => W i ++ v⟩,A.fullImage_nonempty _,
    fun i => (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset (W i) v),
    hgo,?_,he.suffix v⟩
  intro i
  apply Nat.le_floor
  rw [Nat.cast_sub (A.card_act_le _ _)]
  apply (hp.loss_image (W i ++ v)).trans
  refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (hgo i)).trans hB)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le hn)]
  congr 1
  ring

theorem cheap_deficit (hx : 0 < x) (hξ : 0 < ξ)
    (ha : Tendsto (fun i => S.wordDensity i (a i)) atTop (𝓝 x)) :
    ∀ᶠ i in atTop, (powerBudget (S.n i) (1-6*ξ):ℝ) * (S.n i:ℝ)^ξ ≤
      (S.A i).rank (a i) := by
  have hh := (tendsto_rpow_atTop (show 0 < 5*ξ by positivity)).comp S.size_tendsto
  filter_upwards [hh.eventually (eventually_ge_atTop (2/x)),
    ha.eventually (lt_mem_nhds (half_lt_self hx))] with i hi hd
  have hn := S.real_size_pos i
  have hb : x/2 * S.n i ≤ (S.A i).rank (a i) := ((lt_div_iff₀ hn).mp hd).le
  refine le_trans (mul_le_mul_of_nonneg_right (powerBudget_le (1-6*ξ))
    (by positivity)) (le_trans ?_ hb)
  rw [← Real.rpow_add hn,show 1-6*ξ+ξ=1-5*ξ by ring, Real.rpow_sub hn,
    Real.rpow_one,div_le_iff₀ (by positivity)]
  change 2/x ≤ (S.n i:ℝ)^(5*ξ) at hi
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hx).mp hi) hn.le]

theorem cheap_returns (h : P.Regular t x) (ha : Tendsto
    (fun i => S.wordDensity i (a i)) atTop (𝓝 x))
    (hb : ∀ᶠ i in atTop, (a i).length ≤ powerBudget (S.n i) t)
    (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ i in atTop, ∀ v : List (S.Letter i), v.length ≤ powerBudget (S.n i) t →
      (↑((S.A i).rank (a i) -
        ((S.A i).act ((S.A i).fullImage (a i)) (v ++ a i)).card) : ℝ) ≤ τ*S.n i := by
  have hl := ha.sub (triple_budget h)
  rw [sub_self] at hl
  filter_upwards [hb,hl.eventually (gt_mem_nhds hτ)] with i hi hg
  intro v hv
  have hc : (a i ++ (v ++ a i)).length ≤ 3*powerBudget (S.n i) t := by
    simp only [List.length_append]
    omega
  have hu := (S.A i).minRank_le hc
  rw [DFA.rank, DFA.fullImage_append] at hu
  rw [DFA.rank, Nat.cast_sub ((S.A i).card_act_le _ _)]
  change ((S.A i).rank (a i):ℝ) / S.n i -
    ((S.A i).minRank (3 * powerBudget (S.n i) t):ℝ) / S.n i < τ at hg
  rw [← sub_div,div_lt_iff₀ (S.real_size_pos i)] at hg
  exact (sub_le_sub_left (Nat.cast_le.mpr hu) _).trans hg.le

theorem small_error (hn : 1 ≤ (n:ℝ)) :
    (n : ℝ)^(-12:ℝ) * (n:ℝ)^4 ≤ 1 := by
  have h := Real.rpow_le_rpow_of_exponent_le hn (show (-12:ℝ) ≤ -4 by norm_num)
  rw [Real.rpow_neg (Nat.cast_nonneg n) 4,
    show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num, Real.rpow_natCast,← one_div] at h
  exact (le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^4)).mp h

end Cerny.Rowan
