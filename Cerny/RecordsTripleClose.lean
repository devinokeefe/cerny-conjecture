module

public import Cerny.RecordsTripleAmplify
public import Cerny.ThreePulseProbe

/-! # Ratio three. The deterministic pulse excludes positive-density marker lists. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Marker Filter Pulse Real
open scoped Topology

universe u

variable {S : Sequence.{u}} {P : CaseASequence S} {K : ℕ}
  {f β g a r s t t' z z' c : ℝ}

variable {n : ℕ} {δ h : ℝ}

theorem double_budget (hn : 0 < (n:ℝ)) (hu : 2 ≤ (n:ℝ)^(s-t)) :
    2 * powerBudget n t ≤ powerBudget n s := by
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (powerBudget_le t)
    (by norm_num : (0:ℝ) ≤ 2)).trans (rpow_factor hn hu)

theorem probe_cost (P : CaseASequence S) (ha : 2 < a) (hu : a < P.D.p) (K : ℕ) :
    ∀ᶠ i in atTop,
      let Y := (S.A i).fullImage (P.q i).B
      ∃ D : ℕ, 6400*(K*(2*D)) ≤ Y.card ∧
        ∀ w : List (S.Letter i), w.length ≤ powerBudget (S.n i) a →
          Y.card - ((S.A i).act Y w).card ≤ D := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min (sub_pos.mpr ha) (half_pos (sub_pos.mpr hu)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ'
  have hx := P.D.pos.trans P.D.drop
  filter_upwards [P.routed.toCommon.uniform_loss hδ,
    P.routed.toCommon.chart_density.eventually (lt_mem_nhds (half_lt_self hx)),
    eventually_power S hδ (12800*(K:ℝ)/(P.D.x/2))] with i hb hm hpay
  have q := hb a (by linarith only [h₁]) (by linarith only [h₂,hδ])
  let D := (S.A i).activeLoss (P.q i).B (powerBudget (S.n i) a)
  refine ⟨D,?_,fun _ hv => (S.A i).loss_le_activeLoss (q.toGood.duration.trans q.fits) hv⟩
  have hd : (D:ℝ) ≤ (S.n i:ℝ)^(1-δ) := q.upper.trans
    (rpow_le_rpow_of_exponent_le (S.real_size_one i) (by linarith only [h₂]))
  have hy : P.D.x/2 * S.n i ≤ ((S.A i).fullImage (P.q i).B).card :=
    ((lt_div_iff₀ (S.real_size_pos i)).mp hm).le
  have hv := (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 12800*(K:ℝ))).trans
      ((Marker.rpow_pay (S.real_size_pos i) (half_pos hx) hpay).trans hy)
  exact_mod_cast (show (6400:ℝ)*(K*(2*(D:ℝ))) ≤ ((S.A i).fullImage (P.q i).B).card by
    linarith only [hv])

theorem no_pulse (P : CaseASequence S) (probe : Probe.{u})
    (ha : 2 < a) (hu : a < P.D.p) (hh : 2 < h) (hp : h < P.D.p)
    (hs : P.α h < s) (hs' : s < 1) (ht : h + 1 - P.α h < t) :
    ¬ PulseLists P a K t s := by
  rintro ⟨ε,hε,hf⟩
  obtain ⟨y,h₁,h₂⟩ := exists_between hs
  apply hf
  filter_upwards [common_setup P hh hp h₁ (h₂.trans hs') ht,
    probe_cost P ha hu K,
    S.grows.eventually (list_room (half_pos hε)),
    eventually_power S (sub_pos.mpr h₂) 2,
    eventually_power S (sub_pos.mpr (half_lt_self hε)) 2] with i hq hcost hl hc hm
  obtain ⟨⟨u,q⟩,htime,hsize⟩ := hq
  obtain ⟨D,hd,hD⟩ := hcost
  rintro ⟨m,hK,hM,hL⟩
  have hl' : 6400*log (S.n i) < powerBudget (S.n i) ε * log 2 := by
    have hle := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
      (double_budget (S.real_size_pos i) hm)) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    rw [Nat.cast_mul,Nat.cast_ofNat] at hle
    linarith only [hl,hle]
  refine probe q (fun w hw => ⟨(hM w hw).1,hD w (hM w hw).2⟩)
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK)).trans hd) htime ?_ hl' hL
  have hdy := double_budget (S.real_size_pos i) hc
  omega

theorem no_marker (P : CaseASequence S) (progress : Progress.{u}) (probe : Probe.{u}) :
    ¬ MarkerBase P := by
  intro hbase
  obtain ⟨f,β,K,hf,hf',hb,amp⟩ := amplified P progress hbase
  obtain ⟨e,he,hu⟩ := exists_between (lt_min (show 0 < β/6 by positivity)
    (lt_min (show 0 < P.ρ/4 from div_pos P.routed.positive (by norm_num))
      (show 0 < (P.D.p-2)/4 from div_pos (sub_pos.mpr P.D.left_lt) (by norm_num))))
  obtain ⟨he₁,ht⟩ := lt_min_iff.mp hu
  obtain ⟨he₂,he₃⟩ := lt_min_iff.mp ht
  let h := 2+e
  let a := P.α h
  have hh : 2 < h := by unfold h; linarith only [he]
  have hp : h < P.D.p := by unfold h; linarith only [he,he₃]
  obtain ⟨hl,_,hr⟩ := P.times.time h h hh le_rfl hp
  have hlo : 0 < a-5*e := by dsimp [a,h] at *; linarith only [hr,he₂]
  have hhi : a+e < 1 := by dsimp [a,h] at *; linarith only [hl,he₃,he]
  exact no_pulse P probe hf hf' hh hp (show P.α h < a+e from lt_add_of_pos_right a he)
    hhi (show h+1-P.α h < h+1-a+e from lt_add_of_pos_right _ he)
    (amp (a-5*e) (h+1-a+e) (h+1-a+2*e) (a+e) hlo
      (by linarith only [he,hhi]) (lt_of_le_of_lt hl (lt_add_of_pos_right _ he))
      (by linarith only [he]) (by unfold h; linarith only [he])
      (by linarith only [he,hlo]) hhi (by linarith only [he₁]))

end Cerny.Triple

