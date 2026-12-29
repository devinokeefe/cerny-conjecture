module

public import Cerny.KernelOpen
public import Cerny.KernelTransferOne

/-! # Ratio four. The pre-two chart has almost all evaluations distinct

The two charts are kept separate. The single return from the first
open chart has asymptotically full rank because there is no jump at two.
-/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan Pulse Pulse.Sequential
open scoped Classical

universe u

variable {S : Sequence.{u}} {n B d M : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {R : Draw ι} {ρ ε : ℝ}

open Filter
open scoped Topology

theorem pre_two_singletons (P : CaseASequence S) (r : P.PreTwo) (hj : r.j = 1)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ((wide (S.A i) ((S.A i).fullImage (r.first.a i))
      (r.selector.D i) 1).card:ℝ) ≤ ε*S.n i := by
  have hxe : r.x = P.D.x := by simpa [hj] using r.above
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn P.D.left_lt
  have hl := P.D.profile.tendsto_power p
  rw [P.D.first p hp hp'] at hl
  have ha : P.D.x-ε/10 < P.D.x := by linarith
  have hb : P.D.x < P.D.x+ε/10 := by linarith
  have hc : r.x < P.D.x+ε/10 := hxe.trans_lt hb
  have hcost := P.routed.cost (sub_pos.mpr hp)
  rw [show 2+((p:ℝ)-2) = p by ring] at hcost
  filter_upwards [hl.eventually (lt_mem_nhds ha),
    P.routed.toCommon.chart_density.eventually (gt_mem_nhds hb),
    r.first.density.eventually (gt_mem_nhds hc),r.short,
    P.routed.toCommon.good,hcost,open_singletons P r hj (ε/10) (by positivity)] with
      i h₁ h₂ h₃ hshort hq hcost hopen
  have hn := S.real_size_pos i
  have hs : (r.first.a i).length ≤ (P.q i).T := by
    apply hshort.trans
    apply le_trans _ hq.quadratic
    have ht := powerBudget_mono (S.real_size_one i)
      (show 2-20*r.ξ ≤ 2 by linarith only [r.margin])
    exact ht.trans (by apply (Nat.cast_le (α := ℝ)).mp; rw [Nat.cast_pow]
                       simpa using powerBudget_le (n := S.n i) 2)
  have hh : ((P.q i).B ++ r.first.a i).length ≤ powerBudget (S.n i) p := by
    rw [List.length_append]
    apply le_trans _ hcost
    rw [two_mul]
    exact Nat.add_le_add hq.select.short hs
  let A := S.A i
  let X := chart P i
  let Y := A.fullImage (r.first.a i)
  let D := r.selector.D i
  have hL : (P.D.x-ε/10)*S.n i < ((A.act X (r.first.a i)).card:ℝ) := by
    have hh' : (P.D.x-ε/10)*S.n i < (A.minRank (powerBudget (S.n i) p):ℝ) :=
      (lt_div_iff₀ hn).mp h₁
    unfold X chart A
    rw [← DFA.fullImage_append]
    exact hh'.trans_le (Nat.cast_le.mpr ((S.A i).minRank_le hh))
  have hX : (X.card:ℝ) < (P.D.x+ε/10)*S.n i := (div_lt_iff₀ hn).mp h₂
  have hY : (Y.card:ℝ) < (P.D.x+ε/10)*S.n i := (div_lt_iff₀ hn).mp h₃
  have hw : ((wide A Y D 1).card:ℝ) + 4*(A.act X (r.first.a i)).card ≤
      2*Y.card + 2*X.card + 2*(wide A X D 1).card := by
    exact_mod_cast transfer_one D (A.act_subset_fullImage X (r.first.a i))
  change ((wide A X D 1).card:ℝ) ≤ ε/10*S.n i at hopen
  change ((wide A Y D 1).card:ℝ) ≤ ε*S.n i
  linarith only [hL,hX,hY,hw,hopen]

end Cerny.Kernel
