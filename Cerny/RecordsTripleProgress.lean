module

public import Cerny.RecordsMarkReady
public import Cerny.ThreePulseStep

/-! # First tree. Amplification from a positive density of large marker classes. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Marker Filter Pulse Real
open scoped Topology

universe u

variable {S : Sequence.{u}} {P : CaseASequence S} {K : ℕ}
  {f β g a r s t t' z z' c : ℝ}


def Available (P : CaseASequence S) (f : ℝ) (K : ℕ) (β z t : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
    let A := S.A i
    let b := (P.q i).B
    let Y := A.fullImage b
    let n := S.n i
    ∃ m : Code (S.Letter i), m.words.card ≤ K ∧
      (∀ w ∈ m.words, A.act Y w ⊆ Y ∧ w.length ≤ powerBudget n f) ∧
      ∀ L : Finset (List (S.Letter i)), L.card ≤ powerBudget n z →
        (∀ v ∈ L, IsReturn b v ∧ v.length ≤ powerBudget n t) →
        c*n ≤ (m.large A Y L (powerBudget n β)).card

theorem density_room {n D : ℕ} (hn : 1 ≤ (n:ℝ)) (hc : 0 < c)
    (hr : 0 < r) (hra : r < 2*a)
    (hd : (D:ℝ) ≤ (n:ℝ)^(1-4*a))
    (hu : 128 / c ≤ (n:ℝ)^a) :
    16 * (2 * ((powerBudget n r:ℝ)+1) * D + c/64*n) ≤ c*n := by
  have hp := zero_lt_one.trans_le hn
  have hs := rpow_pay hp hc hu
  have hJ : (powerBudget n r:ℝ) + 1 ≤ 2 * (n:ℝ)^r := by
    linarith only [powerBudget_le (n:=n) r,one_le_rpow hn hr.le]
  have hL := mul_le_mul hJ hd (Nat.cast_nonneg _) (by positivity)
  rw [mul_assoc,← rpow_add hp] at hL
  have hx : (n:ℝ)^(r+(1-4*a)) ≤ (n:ℝ)^(1-a) :=
    rpow_le_rpow_of_exponent_le hn (by linarith only [hra,hr])
  linarith only [hs,hL,hx,mul_pos hc hp]

theorem narrow {α : ℝ} {n J : ℕ}
    (hc : 0 < c) (hn : 0 < (n:ℝ))
    (hgap : 1/c ≤ (n:ℝ)^(α-a)) (h : 32*log n/J ≤ (n:ℝ)^(-α)) :
    32*log n/(c*J) ≤ (n:ℝ)^(-a) := by
  have hu := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/c)
  rw [show 1/c * (32*log n/J) = 32*log n/(c*J) by ring] at hu
  exact hu.trans (rpow_factor hn
    (by rw [show -a - -α = α-a by ring]; exact hgap))

theorem Available.jump (h : Available P f K β z t') (progress : Progress.{u})
    (ha : 0 < a) (hp : 2+9*a < P.D.p) (hs : 0 < s) (hβ : s < β)
    (hz : a+z' < z) (hz' : 0 < z') (ht : P.D.p < t) (ht' : t < t')
    (hg : g < 1) (hsg : g < s+a) :
    Available P f K g z' t ∧ PulseLists P f K t g := by
  obtain ⟨c,hc,hbase⟩ := h
  obtain ⟨_,κ,_,hκ,hrec⟩ := P.D.record
  have hx := P.D.pos.trans P.D.drop
  obtain ⟨τ,hτ,hd⟩ := Marker.growth.{u,u} hs ha hg hsg
    (by positivity : 0 < c/64) hκ (by positivity : 0 < 4*a)
  obtain ⟨α,hα₀,hα'⟩ := exists_between (lt_min (show a < (P.D.p-2)/9 by linarith only [hp])
    (show a < z-z' by linarith only [hz]))
  obtain ⟨hp',hz₀⟩ := lt_min_iff.mp hα'
  have hα := ha.trans hα₀
  obtain ⟨r,har,hr⟩ := exists_between
    (lt_min (show α < 2*α by linarith only [hα]) hz₀)
  obtain ⟨hra,hrz⟩ := lt_min_iff.mp hr
  have hstage := Marker.ready P hα (by linarith only [hp']) har hra hs hβ
    (show r+z' < z by linarith only [hrz]) ht ht' (show (0:ℝ) < 1 by norm_num)
  have hfull : ∀ᶠ i in atTop,
      let A := S.A i
      let b := (P.q i).B
      let Y := A.fullImage b
      let n := S.n i
      ∃ m : Code (S.Letter i), m.words.card ≤ K ∧
        (∀ w ∈ m.words, A.act Y w ⊆ Y ∧ w.length ≤ powerBudget n f) ∧
        ∀ L : Finset (List (S.Letter i)), L.card ≤ powerBudget n z' →
          (∀ v ∈ L, IsReturn b v ∧ v.length ≤ powerBudget n t) →
          P.D.x/4*n ≤ (m.large A Y L (powerBudget n g)).card ∧
          64 * (Y \ m.large A Y L (powerBudget n g)).card ≤ A.rank b := by
    filter_upwards [hbase,hrec,S.grows.eventually hd,hstage,
      P.routed.toCommon.chart_density.eventually (lt_mem_nhds (half_lt_self hx)),
      Pulse.eventually_power S hα (128/c),
      Pulse.eventually_power S (sub_pos.mpr hα₀) (1/c),
      Pulse.eventually_power S hτ (64/(P.D.x/2))]
      with i hb hr' hm hs' hdens hd' hdiam hfrac
    obtain ⟨m,hK,hmem,hM⟩ := hb
    obtain ⟨D,q⟩ := hs'
    have hn := S.real_size_one i
    have hp := S.real_size_pos i
    refine ⟨m,hK,hmem,?_⟩
    intro L hl hL
    let A := S.A i
    let b := (P.q i).B
    let Y := A.fullImage b
    let n := S.n i
    obtain ⟨Q,R,hQ,hR,hnc,hmet⟩ := q.stable.pairs (m.colour A Y L) b
    have hcost := density_room hn hc (hα.trans har) hra q.bound hd'
    obtain ⟨U,hU,hfreq,hδ⟩ :=
      progress q.nbig q.many hc (by positivity : 0 ≤ c/64) hcost q.blocks hQ hR q.loss
        (fun w hw => (hmem w hw).1) hL (fun M hm hm' =>
          hM M (hm.trans ((Nat.mul_le_mul_left _ hl).trans q.count))
            (fun v hv => ⟨(hm' v hv).1,(hm' v hv).2.trans q.time⟩))
    have hsmall : ((Y \ m.large A Y L (powerBudget n g)).card:ℝ) ≤ (n:ℝ)^(1-τ) := by
      rw [Code.complement]
      apply hm A Y Q R b _ U hr'.2.2.1 rfl _ _ _
        ((div_le_div_of_nonneg_right q.size (by norm_num)).trans hU) hfreq
        (fun x hx y hy => (hδ x hx y hy).trans (narrow hc hp hdiam q.diameter))
      · intro j
        apply ((Nat.cast_le.mpr (q.loss _ ((hR j).trans (by omega)))).trans q.bound).trans
        exact rpow_le_rpow_of_exponent_le hn (by linarith only [hα₀])
      · intro x y hne v hv hxy
        apply hnc x y hne v hv
        exact lt_of_le_of_lt (rpow_le_rpow_of_exponent_le hn (neg_le_neg hα₀.le)) hxy
      · exact fun x y v hv => (hmet x y v hv).trans
          (rpow_le_rpow_of_exponent_le hn (neg_le_neg hα₀.le))
    have hpay := rpow_pay hp (half_pos hx) hfrac
    have hsize : P.D.x / 2 * n ≤ (Y.card:ℝ) := ((lt_div_iff₀ hp).mp hdens).le
    have hy : Y.card - (m.large A Y L (powerBudget n g)).card ≤
        (Y \ m.large A Y L (powerBudget n g)).card := Finset.le_card_sdiff _ _
    have hv := Nat.cast_le (α:=ℝ) |>.mpr hy
    rw [Nat.cast_sub (Finset.card_le_card (show m.large A Y L (powerBudget n g) ⊆ Y from
      Finset.filter_subset _ _))] at hv
    constructor
    · linarith only [hsmall,hpay,hsize,hv,mul_pos hx hp]
    · change 64 * (Y \ m.large A Y L (powerBudget n g)).card ≤ Y.card
      exact_mod_cast (show (64:ℝ)*(Y \ m.large A Y L (powerBudget n g)).card ≤ Y.card by
        linarith only [hsmall,hpay,hsize])
  constructor
  · refine ⟨P.D.x/4, by positivity, ?_⟩
    filter_upwards [hfull] with i hi
    obtain ⟨m,hK,hmem,hM⟩ := hi
    exact ⟨m,hK,hmem,fun L hl hL => (hM L hl hL).1⟩
  · refine ⟨z',hz',Eventually.frequently ?_⟩
    filter_upwards [hfull] with i hi
    obtain ⟨m,hK,hmem,hM⟩ := hi
    exact ⟨m,hK,hmem,fun L hl hL => (hM L hl hL).2⟩

end Cerny.Triple

