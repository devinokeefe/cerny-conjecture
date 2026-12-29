module

public import Cerny.RecordsStopScalar
public import Cerny.RecordsStopChoices

/-!
# Low ordered count yields a physical mixer below exponent two

The long readout is used to name a small set of probe records.
The only physical commands in the mixer are the insertion suffix
and the independently chosen short fan product.
-/

@[expose] public section

namespace Cerny.CaseASequence

open Filter Short

universe u

theorem SmallReturns.cheap {S : Sequence.{u}} {A : CaseASequence S} {p γ : ℝ}
    (h : A.SmallReturns p γ) : ∃ t : ℝ, Rowan.Cheap S t := by
  obtain ⟨σ,hσ,hu⟩ := exists_between
    (lt_min (by norm_num : (0:ℝ)<1/50)
      (by have := h.positive; positivity : (0:ℝ)<γ/40))
  obtain ⟨hs,hg⟩ := lt_min_iff.mp hu
  have hm : 40*σ ≤ γ := by linarith only [hg]
  have hx := A.D.pos.trans A.D.drop
  have hδ := half_pos hx
  obtain ⟨j,hj⟩ := exists_nat_gt (12/σ)
  have hj' : 0 < j := Nat.cast_pos.mp (lt_trans (by positivity) hj)
  rw [div_lt_iff₀ hσ] at hj
  have ht := (tendsto_rpow_atTop hσ).comp S.size_tendsto
  have hden := A.routed.toCommon.chart_density
  refine ⟨2-σ, by linarith only [hs],by linarith only [hσ],?_⟩
  filter_upwards [eventual_scale S hσ hs.le, h.bound,
    eventual_pair A hσ (by linarith only [hs]),
    ht.eventually (eventually_ge_atTop (4*j : ℝ)),
    ht.eventually (eventually_ge_atTop (4/(A.D.x/2)^2)),
    ht.eventually (eventually_ge_atTop (4/A.D.x)),
    hden.eventually (lt_mem_nhds (show 3*A.D.x/4 < A.D.x by linarith only [hx]))]
    with i s hi hpair hb hr hu hy
  have hn := S.real_size_pos i
  have hm' := power_margin (S.real_size_one i) hm
  have hd := s.dense (b:=(A.q i).B) (A:=S.A i) hx hu hy
  have hl : (powerBudget (S.n i) (1+σ):ℝ) ≤ (S.n i:ℝ)*(S.n i:ℝ)^σ := by
    simpa only [Real.rpow_add hn,Real.rpow_one] using
      (powerBudget_le (n:=S.n i) (1+σ))
  have hz : (S.n i)^2 ≤ powerBudget (S.n i) p := by
    apply Nat.le_floor
    rw [Nat.cast_pow,← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (S.real_size_one i) h.left.le
  have hw := s.mixer hl hz hpair (hi.1.trans hm')
    (fun v hv => (hi.2 v hv).trans hm') (A.D.strict i).1.connected hδ hd
  exact s.amplify hl hw hj' hδ (by linarith only [hj]) hb
    ((div_le_iff₀ (by positivity)).mp hr)

end Cerny.CaseASequence
