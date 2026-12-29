module

public import Cerny.KernelCover
public import Cerny.KernelScales

/-!
# Evaluations. Transferring support from pre-two to the first open chart

This step requires equality of the limiting ranks. Neither chart is
identified with the other.
-/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan
open scoped Classical

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {r : Fin n → ℝ} {M : ℕ}

open Real Filter

theorem retained (hi : A.act X b ⊆ Y) {x : ℝ}
    (hsize : (X.card:ℝ) ≤ 9*x/8)
    (himage : 7*x/8 ≤ (A.act X b).card)
    (hsmall : ((X \ active A X D).card:ℝ) ≤ X.card/8) :
    x/4 ≤ (active A Y D).card := by
  have ht := (Nat.cast_le (α := ℝ)).mpr (transfer D hi)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub (A.card_act_le _ _)] at ht
  linarith only [ht,hsize,himage,hsmall]

theorem missing {X : Finset (Fin n)} {d : ℕ} {ρ ξ : ℝ}
    (hn : 1 ≤ (n:ℝ)) (hξ : ξ ≤ 4) (hbig : 80 ≤ (n:ℝ)^ξ)
    (hd : d*(n:ℝ)^ξ ≤ X.card) (hρ : ρ * (n:ℝ)^4 ≤ 1)
    (hl : ((X \ active A X D).card:ℝ) ≤ 2 * (X.card * ρ + 4*d)) :
    ((X \ active A X D).card:ℝ) ≤ X.card/8 := by
  have hd' := (mul_le_mul_of_nonneg_left hbig
    (Nat.cast_nonneg (α := ℝ) d)).trans hd
  have h₄ : 80 ≤ (n:ℝ)^4 := by
    simpa using hbig.trans (rpow_le_rpow_of_exponent_le hn hξ)
  have hρ' : ρ ≤ 1/80 := by
    by_cases ht : 0 ≤ ρ
    · linarith only [hρ,mul_le_mul_of_nonneg_left h₄ ht]
    linarith only [ht]
  linarith only [hl, hd', mul_le_mul_of_nonneg_left hρ' (Nat.cast_nonneg (α := ℝ) X.card)]

variable {S : Sequence.{u}}

theorem carried (P : CaseASequence S) (r : P.PreTwo) (hj : r.j = 1) :
    ∀ᶠ i in atTop, P.D.x/4*S.n i ≤
      ((active (S.A i) (chart P i) (r.selector.D i)).card:ℝ) := by
  have hx := P.D.pos.trans P.D.drop
  have hxe : r.x = P.D.x := by simpa [hj] using r.above
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn P.D.left_lt
  have hl := P.D.profile.tendsto_power p
  rw [P.D.first p hp hp'] at hl
  have ha : 7*P.D.x/8 < P.D.x := by linarith only [hx]
  have hb : r.x < 9*P.D.x/8 := by rw [hxe]; linarith only [hx]
  have hcost := P.routed.cost (sub_pos.mpr hp)
  rw [show 2+((p:ℝ)-2) = p by ring] at hcost
  filter_upwards [hl.eventually (lt_mem_nhds ha),
    r.first.density.eventually (gt_mem_nhds hb),r.short,
    P.routed.toCommon.good,hcost,r.toSupportedChart.large,r.first.ready,
    Pulse.eventually_power S r.margin 80] with i h₁ h₂ hshort hq hcost hsup hready hbig
  have hn := S.real_size_pos i
  have hs : (r.first.a i).length ≤ (P.q i).T := by
    apply hshort.trans
    apply le_trans _ hq.quadratic
    have ht := powerBudget_mono (S.real_size_one i)
      (show 2-20*r.ξ ≤ 2 by linarith only [r.margin])
    exact ht.trans (by apply (Nat.cast_le (α := ℝ)).mp; rw [Nat.cast_pow]
                       simpa using powerBudget_le (n := S.n i) 2)
  have hh : (r.first.a i ++ (P.q i).B).length ≤ powerBudget (S.n i) p := by
    rw [List.length_append]
    apply le_trans _ hcost
    rw [two_mul]
    exact Nat.add_le_add hs hq.select.short
  rw [show P.D.x/4*S.n i = (P.D.x*S.n i)/4 by ring]
  refine retained ((S.A i).act_subset_fullImage ((S.A i).fullImage (r.first.a i))
    (P.q i).B) ?_ ?_ ?_
  · have hi : ((S.A i).rank (r.first.a i) : ℝ) < 9*P.D.x/8*S.n i :=
      (div_lt_iff₀ hn).mp h₂
    rw [show 9*(P.D.x*S.n i)/8 = 9*P.D.x/8*S.n i by ring]
    exact hi.le
  · rw [← DFA.fullImage_append]
    have hi : 7*P.D.x/8*S.n i < ((S.A i).minRank (powerBudget (S.n i) p):ℝ) :=
      (lt_div_iff₀ hn).mp h₁
    rw [show 7*(P.D.x*S.n i)/8 = 7*P.D.x/8*S.n i by ring]
    exact hi.le.trans (Nat.cast_le.mpr ((S.A i).minRank_le hh))
  exact missing (S.real_size_one i) (r.small.trans (by norm_num)) hbig
    hready.2.2.1 hready.2.2.2 hsup

end Cerny.Kernel
