module

public import Cerny.RatioTwoPower

/-!
# Physical ratio two. One support common to every list

The physical ratio is the integer D.k comparing the first and last
open plateaux above two. The bound only uses sparse routing and a
calibration estimate with strictly more slack than the list exponent.
-/

@[expose] public section

namespace Cerny.RatioTwo

open Filter Pulse Stat Weight

universe u

variable {S : Sequence.{u}} (P : CaseASequence S)
    {δ b β s z w t c : ℝ}

theorem base_of_calibration (hk : P.D.k = 2)
    (hd : 0 < δ) (hβ : β < δ) (hw : z < w) (hs : 0 < s)
    (hroute : ∀ᶠ i in atTop, ∃ G : Draw (S.Letter i),
      Rowan.Route (S.A i) ((S.A i).fullImage (P.q i).B) G
        (powerBudget (S.n i) b) (powerBudget (S.n i) (1-δ)) ((S.n i:ℝ)^(-12:ℝ)) ∧
      Rowan.thinOn (S.A i) ((S.A i).fullImage (P.q i).B) G
        (powerBudget (S.n i) δ) ((S.n i:ℝ)^(-δ)))
    (hcal : ∀ᶠ i in atTop, ∀ G : Draw (S.Letter i),
      Rowan.Route (S.A i) ((S.A i).fullImage (P.q i).B) G
        (powerBudget (S.n i) b) (powerBudget (S.n i) (1-δ)) ((S.n i:ℝ)^(-12:ℝ)) →
      ∃ X Z u p, Calibration (S.A i) ((S.A i).fullImage (P.q i).B) G X Z u p
        P.D.k c (2*powerBudget (S.n i) t) ((S.n i:ℝ)^(1-s)) ((S.n i:ℝ)^(1-w))) :
    Pulse.Base P β z t := by
  obtain ⟨σ,hσ,hσ'⟩ := exists_between
    (half_pos (lt_min hd (lt_min hs (sub_pos.mpr hw))))
  have hh : 2*σ ≤ min δ (min s (w-z)) := by linarith only [hσ']
  obtain ⟨ha,hb⟩ := le_min_iff.mp hh
  obtain ⟨hb,hc⟩ := le_min_iff.mp hb
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hroute,hcal,eventually_power S hσ 14,
    eventually_power S (sub_pos.mpr hβ) 2] with i hi hm hr hk'
  obtain ⟨G,g,ht⟩ := hi
  obtain ⟨X,Z,u,p,q⟩ := hm G g
  rw [hk] at q
  obtain ⟨hx,hl⟩ := under_budget (S.real_size_one i) hσ ha hb hc hr hk' q g ht
  refine ⟨X,q.inside,hx,?_⟩
  intro L hL hret
  exact hl L hL (fun v hv => ⟨(hret v hv).1,(hret v hv).2.trans (by omega)⟩)

end Cerny.RatioTwo
