module

public import Cerny.RecordsStopFinite
public import Cerny.S2Factor
public import Cerny.FanLimit

/-!
# Low ordered count. The physical two-branch test

Use the fixed terminal price solely to obtain a protected target
of linear size for the prescribed-target fan. This does not assert
that its density equals the last open density.
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

open Filter
open scoped Topology

variable {S : Sequence.{u}} {σ : ℝ}

theorem early_short (P : CaseASequence S) : S.Subcubic (fun i => (P.q i).B.length) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (S.subcubic_power (show (5:ℝ)/2 < 3 by norm_num))
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [P.routed.good,P.routed.short _ (by norm_num : (2:ℝ)<5/2)]
    with i hg hs
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hg.duration.trans hs)) (by positivity)

theorem protected_terminal (D : S.ProfileDrop) (hs : σ < 1) :
    ∀ᶠ i in atTop, (S.A i).Protected ((S.A i).fullImage (D.terminalWord i))
      (powerBudget (S.n i) (1+σ)) := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hs)).comp S.size_tendsto
  filter_upwards [ht.eventually (eventually_gt_atTop D.C)] with i hi
  have hp := S.real_size_pos i
  have hc := zero_lt_one.trans_le D.C_ge
  apply (D.terminalPrice i).protected_image (by positivity)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (powerBudget_le (1+σ))
    (by positivity)) _
  rw [div_mul_eq_mul_div,div_lt_one (by positivity)]
  change D.C < (S.n i:ℝ)^(1-σ) at hi
  apply (mul_lt_mul_of_pos_right hi (by positivity :
    (0:ℝ)<(S.n i:ℝ)^(1+σ))).trans_eq
  rw [← Real.rpow_add hp,show 1-σ+(1+σ)=2 by ring,Real.rpow_two]

theorem eventual_pair (P : CaseASequence S) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∀ᶠ i in atTop, PairChoice (S.A i) (P.q i).B ((S.n i)^2)
      (powerBudget (S.n i) (1+σ)) := by
  let D := P.D
  have hz := D.ζ_pos
  obtain ⟨_,β,_,hb,hrec⟩ := D.record
  obtain ⟨_,ξ,_,hξ,_,hf⟩ := Fan.eventually_fans.{u} hz hb hσ
  have hpow := (tendsto_rpow_atTop hξ).comp S.size_tendsto
  have ha := Stat.subcubic_price (S.subcubic_square.add (early_short P)) D.C
  have hx : D.ζ*3/2 < D.profile.terminal := by linarith only [hz,D.terminal_bounds.1]
  filter_upwards [hrec,protected_terminal D hσ',
    hpow.eventually (eventually_ge_atTop 2),S.grows.eventually hf,
    D.terminalRank.eventually (lt_mem_nhds hx),
    ha.eventually (gt_mem_nhds (by positivity : 0 < D.ζ/16))]
    with i hi hr hsize hfan hd hl
  let R := (S.A i).fullImage (D.terminalWord i)
  have hn := S.real_size_pos i
  have hc := zero_lt_one.trans_le D.C_ge
  have hd' : D.ζ*3/2 * S.n i < (R.card:ℝ) := (lt_div_iff₀ hn).mp hd
  apply pair_choice (R:=R) (α:=D.ζ) (D:=D.ζ/16*S.n i) (by linarith only [hd'])
  · intro v hv
    apply ((D.terminalPrice i).loss_image _).trans
    apply le_trans _ ((div_lt_iff₀ hn).mp hl).le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [List.length_append]
    exact Nat.cast_le.mpr (Nat.add_le_add hv le_rfl)
  intro T ht hT x y hxy
  have hs : 2 ≤ Fan.size (S.n i) ξ := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_ofNat]
    exact le_trans hsize (Fan.size_lower _ _)
  exact ⟨_,hs,(hfan (S.Letter i) (S.A i) T hi.1 hi.2.1 hi.2.2.1 hT
    (hr.restrict ht)).2 _ _ hxy⟩

end Cerny.Short
