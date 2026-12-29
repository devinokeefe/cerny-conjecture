module

public import Cerny.FourCrossScale
public import Cerny.RecordsMarkStages

/-! # Ratio four. Uniform power saving in rank across exponent two -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Real Filter RankGrowth Stat Rowan
open scoped Topology

universe u

variable {n H m s L h : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {S : Sequence.{u}} {ξ : ℝ}

variable {P : CaseASequence S}

def EarlyRank (P : CaseASequence S) (r : P.PreTwo) : Prop :=
  ∃ h δ : ℝ, 2 < h ∧ h < P.D.p ∧ 0 < δ ∧
    ∀ᶠ i in atTop, ((S.A i).rank (r.first.a i):ℝ) ≤
      (S.A i).rankR (powerBudget (S.n i) h) + (S.n i:ℝ)^(1-δ)

theorem EarlyRank.mono {r r' : P.PreTwo} (h : EarlyRank P r)
    (hr : ∀ i, (S.A i).rank (r'.first.a i) ≤ (S.A i).rank (r.first.a i)) :
    EarlyRank P r' := by
  obtain ⟨x,d,hx,hu,hd,hh⟩ := h
  exact ⟨x,d,hx,hu,hd,hh.mono fun i hi => (Nat.cast_le.mpr (hr i)).trans hi⟩

theorem cross_limit (r : P.PreTwo) (hj : r.j = 1)
    (hξ : 0 < ξ) (hq : r.q < 2-30*ξ) (hp : 2+20*ξ < P.D.p) :
    ∀ᶠ i in atTop, (S.A i).rankR (powerBudget (S.n i) (2-20*ξ)) -
      (S.A i).rankR (powerBudget (S.n i) (2+10*ξ)) ≤ (S.n i:ℝ)^(1-6*ξ) := by
  have hrec := P.D.record
  have hche := r.cheap.compare hrec (r.below.trans hq)
  have hx : r.x = P.D.x := by simpa [hj] using r.above
  have ha := (r.interval.regular hq (by linarith only [hξ])).tendsto_budget
  have hd := (P.D.first.regular (by linarith only [hξ]) hp).tendsto_budget
  rw [hx] at ha
  have hpos := P.D.pos.trans P.D.drop
  have hgap := ((ha.sub hd).const_mul 128).eventually_lt hd (by linarith only [hpos])
  have ht := (isLittleO_log_rpow_atTop (show 0 < 10*ξ by positivity)).tendsto_div_nhds_zero.comp
    S.size_tendsto
  have htwo : 0 < log 2 := log_pos (by norm_num)
  have hlog := ht.eventually (gt_mem_nhds (show 0 < log 2/8 by positivity))
  filter_upwards [hche,hgap,hlog,Pulse.eventually_power S (show 0 < 4*ξ by positivity) 21,
    S.size_tendsto.eventually (eventually_ge_atTop 2)] with i hi hg hl hb hn
  obtain ⟨L,hc,hL⟩ := hi
  have hn' := S.real_size_pos i
  refine cross_powers hn hξ (by linarith only [r.cheap.lower,r.below,hq,hξ]) hc hL ?_ hb ?_
  · change log (S.n i)/(S.n i:ℝ)^(10*ξ) < log 2/8 at hl
    rw [← mul_div_assoc,div_le_iff₀ htwo]
    linarith only [(div_lt_iff₀ (by positivity : 0 < (S.n i:ℝ)^(10*ξ))).mp hl]
  · change 128 * (S.density i (powerBudget (S.n i) (2-30*ξ)) -
      S.density i (powerBudget (S.n i) (2+20*ξ))) <
        S.density i (powerBudget (S.n i) (2+20*ξ)) at hg
    unfold Sequence.density at hg
    rw [← sub_div, ← mul_div_assoc,div_lt_div_iff_of_pos_right hn'] at hg
    linarith only [hg]

end Cerny.Four
