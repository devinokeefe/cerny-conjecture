module

public import Cerny.RecordsWeightMargin
public import Cerny.RowanRatioLimit

/-! # G. A power-accurate weighted terminal for every early mixer. -/

@[expose] public section
noncomputable section

namespace Cerny.Weight

open Stat Diffuse Rowan

universe u

variable {n k T H B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z : Finset (Fin n)} {G F : Draw ι} {ρ c M E : ℝ}
    {a w : List ι} {p : Fin n → ℝ}

open Filter

theorem calibration {S : Sequence.{u}} (P : CaseASequence S) {γ b t ℓ z : ℝ}
    (hγ : 0 < γ) (hb : 2 < b) (hp : b < P.D.p)
    (ht : P.D.p < t) (hq : P.D.q < ℓ) (hr : ℓ < 3)
    (hz : 0 < z) (hzt : t + z < ℓ) :
    ∃ c s : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < s ∧ ∀ᶠ i in atTop, ∀ G : Draw (S.Letter i),
      Route (S.A i) ((S.A i).fullImage (P.q i).B) G (powerBudget (S.n i) b)
        (powerBudget (S.n i) (1-γ)) ((S.n i:ℝ)^(-12:ℝ)) →
      ∃ X Z u p, Calibration (S.A i) ((S.A i).fullImage (P.q i).B) G X Z u p P.D.k c
        (2 * powerBudget (S.n i) t) ((S.n i:ℝ)^(1-s)) ((S.n i:ℝ)^(1-z)) := by
  obtain ⟨w,hw⟩ := S.exists_interior_price ℓ
  have hqt := P.D.left_lt.trans P.D.ordered
  have htl := hb.trans (hp.trans ht)
  obtain ⟨hd,hl⟩ := P.D.last.interior_chart P.D.record hqt.le le_rfl hq hr hw
  have hden := P.routed.toCommon.chart_density
  have hratio := First.ratio_close hden P.D.pos P.D.multiple hd
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2)
    (lt_min (half_pos hγ) (lt_min (half_pos (sub_pos.mpr hq)) (half_pos (sub_pos.mpr hzt)))))
  obtain ⟨ha,hg,hq',ht'⟩ := show s < 1/2 ∧ s < γ/2 ∧ s < (ℓ-P.D.q)/2 ∧ s < (ℓ-(t+z))/2 by
    simpa only [lt_min_iff] using hs'
  have hlen := hl (ℓ-2*s) (by linarith only [hq'])
  have hx := P.D.pos.trans P.D.drop
  have hα := half_pos hx
  obtain ⟨m,hm⟩ := exists_nat_gt (1/s)
  rw [div_lt_iff₀ hs, mul_comm] at hm
  obtain ⟨J,hJ⟩ := exists_nat_gt (2 / lower m P.D.k)
  have hlow := lower_pos m P.D.k
  have hj : 0 < (J:ℝ) := lt_trans (by positivity) hJ
  rw [div_lt_iff₀ hlow] at hJ
  have hc : 1 / (4*(J:ℝ)) ≤ lower m P.D.k / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hJ]
  have hlim := (tendsto_rpow_atTop hs).comp S.size_tendsto
  refine ⟨lower m P.D.k,s,hlow,lower_le ..,hs,?_⟩
  filter_upwards [hratio, S.size_tendsto.eventually (eventually_gt_atTop 1),
    hlen.eventually (gt_mem_nhds zero_lt_one),
    hden.eventually (lt_mem_nhds (half_lt_self hx)),
    hlim.eventually (eventually_ge_atTop (2*((m:ℝ)+7)/(P.D.x/2))),
    hlim.eventually (eventually_ge_atTop ((m:ℝ)+4)),
    hlim.eventually (eventually_ge_atTop (14 * penalty P.D.k (radius J))),
    hlim.eventually (eventually_ge_atTop (32 * (J:ℝ) * (m+4:ℝ)))]
    with i hi hn hl' hd' hfloor hM hC hE
  intro G g
  have hN := S.real_size_pos i
  have hL := (div_lt_iff₀ (Real.rpow_pos_of_pos hN (ℓ-2*s))).mp hl'
  rw [one_mul] at hL
  have hT : (↑(2 * powerBudget (S.n i) t) : ℝ) ≤ 2 * (S.n i:ℝ)^t := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (powerBudget_le t) (by norm_num)
  have hY : P.D.x / 2 * S.n i ≤ ((S.A i).fullImage (P.q i).B).card :=
    ((lt_div_iff₀ hN).mp hd').le
  have hY' : (((S.A i).fullImage (P.q i).B).card:ℝ) ≤ S.n i :=
    Nat.cast_le.mpr (((S.A i).rank_le_card _).trans_eq (Fintype.card_fin _))
  have hJ' : 1 ≤ J := Nat.cast_pos.mp hj
  obtain ⟨hd₁,hρ,h₁,h₂,h₃⟩ := controls (s:=s) (z:=z) (S.real_size_one i) hJ'
    (by linarith only [hg] : 2*s ≤ γ) (by linarith only [ha])
    (by linarith only [ht',hz] : t+2*s ≤ ℓ) (by linarith only [ht',hs])
    (by linarith only [ht',htl,hr,hs]) (hp.trans ht).le hL.le
    (powerBudget_le b) hT (powerBudget_le (1-γ)) hM hC hE
  exact finite g hJ' hc (by positivity : 0 ≤ (S.n i:ℝ)^(1-ℓ)) rfl hi
    (hw i).loss_image (by positivity : 0 ≤ (S.n i:ℝ)^(-s))
    (side hN g.positive hY hY' hfloor hα hd₁ hρ g.nonneg)
    (shrink hn hm) h₁ h₂ h₃

end Cerny.Weight

