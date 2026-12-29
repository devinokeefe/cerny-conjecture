module

public import Cerny.RecordsMarkReady
public import Cerny.MarkerGrowth
public import Cerny.PulseSequence

/-! # G. Amplifying the threshold for rare marker patterns. -/

@[expose] public section
noncomputable section

namespace Cerny.Pulse

open Marker Filter

universe u

variable {S : Sequence.{u}} {P : CaseASequence S} {β g z z' t t' a r s : ℝ}

theorem sites_eq_small {n : ℕ} {ι : Type u} (A : DFA ι (Fin n))
    (b : List ι) (X : Finset (Fin n)) (L : Finset (List ι)) (K : ℕ) :
    sites A b X L K = Marker.small (A.fullImage b) (pattern A X L) K := by
  classical
  ext x
  rw [mem_sites,Marker.small,Finset.mem_filter]
  simp only [eq_pattern]

theorem Base.jump (h : Base P β z t')
    (ha : 0 < a) (hp : 2+9*a ≤ P.D.p) (har : a < r) (hra : r < 2*a)
    (hs : 0 < s) (hβ : s < β) (hz : r+z' < z)
    (ht : P.D.p < t) (ht' : t < t') (hg : g < 1) (hsg : g < s+a) :
    Base P g z' t := by
  obtain ⟨μ,hμ,hbase⟩ := h
  obtain ⟨_,κ,_,hκ,hrec⟩ := P.D.record
  have hx := P.D.pos.trans P.D.drop
  obtain ⟨τ,hτ,hd⟩ := Marker.growth.{u,u} hs ha hg hsg
    (by positivity : 0 < P.D.x/2/64) hκ (by positivity : 0 < 4*a)
  refine ⟨min μ τ,lt_min hμ hτ,?_⟩
  filter_upwards [hbase,hrec,S.grows.eventually hd,
    Marker.ready P ha hp har hra hs hβ hz ht ht' hμ] with i hb hc hm hr
  obtain ⟨X,hX,hmiss,hh⟩ := hb
  obtain ⟨D,q⟩ := hr
  have hn := S.real_size_one i
  refine ⟨X,hX,hmiss.trans (Real.rpow_le_rpow_of_exponent_le hn
    (sub_le_sub_left (min_le_left _ _) _)),?_⟩
  intro L hl hL
  obtain ⟨Q,R,hQ,hR,hnc,hmet⟩ := q.stable.pairs (pattern (S.A i) X L) (P.q i).B
  obtain ⟨U,hU,hfreq,hdiam⟩ := sequence q.nbig q.many q.freq q.dense q.blocks hQ hR q.loss hX hL
    (fun M hm hm' => hh M (hm.trans ((Nat.mul_le_mul_left _ hl).trans q.count))
      (fun v hv => ⟨(hm' v hv).1,(hm' v hv).2.trans q.time⟩))
  rw [sites_eq_small]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hn
    (sub_le_sub_left (min_le_right μ τ) 1))
  apply hm _ _ Q R _ _ U hc.2.2.1 rfl _ hnc hmet
    ((div_le_div_of_nonneg_right q.size (by norm_num)).trans hU) hfreq
    (fun x hx y hy => (hdiam x hx y hy).trans q.diameter)
  intro j
  exact (Nat.cast_le.mpr (q.loss _ ((hR j).trans (by omega)))).trans q.bound

end Cerny.Pulse

