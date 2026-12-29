module

public import Cerny.CaseATreeScales
public import Cerny.ThreeMarkerFinite

/-! # Pre-two ratio three. One marker for all later lists -/

public section

namespace Cerny.Triple

open Filter

universe u

variable {S : Sequence.{u}}

/-- The first tree and the sparse pairs are on the same chart. -/
theorem marker_base_of_three (P : CaseASequence S) (r : P.PreTwo)
    (hk : P.D.k = 3) (hj : r.j = 1) : MarkerBase P := by
  obtain ⟨a,b,β,γ,d,c,K,J,hb,hb',hβ,hc,hd,hJ,h⟩ := tree_scales P r hk hj
  refine ⟨b,β,c,(J+1)^(J+J),hb,hb',hβ,hc,?_⟩
  intro z t hz ht hzt
  obtain ⟨v,hv⟩ := h z t hz ht hzt
  filter_upwards [hv] with i hi
  obtain ⟨⟨G,ρ,ρ',Z,U,f,Ω,inst,p,C,hs,hT⟩,hsmall,hcost,hh⟩ := hi
  let _ : Fintype Ω := inst
  have hn : 0 < S.n i := by exact_mod_cast S.real_size_pos i
  have hroom := hcost.trans (powerBudget_mono (S.real_size_one i) (hb'.trans ht).le)
  obtain ⟨m,hm,hmem,hall⟩ := finite (T := powerBudget (S.n i) t)
    (R := powerBudget (S.n i) β) hs hT hn (by positivity) hd.le (by positivity)
      hJ hsmall (by omega)
  refine ⟨m,hm,fun w hw => ⟨(hmem w hw).1,(hmem w hw).2.trans
    ((Nat.mul_le_mul_right _ (show J+J+1 ≤ J+J+2 by omega)).trans hcost)⟩,?_⟩
  intro L hl hv'
  exact hh L.card hl _ (hall L fun q hq =>
    ⟨RatioTwo.act_inside (Finset.Subset.refl _) (hv' q hq).1,(hv' q hq).2⟩)

end Cerny.Triple
