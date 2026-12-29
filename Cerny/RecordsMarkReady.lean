module

public import Cerny.RecordsMarkRoom

/-! # G. Uniform costs and room at one amplification step. -/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Stat Short

universe u v

variable {n i B T : ℕ} {ι : Type u} {σ : Type v} {A : DFA ι (Fin n)}
    {Y : Finset (Fin n)} {L R : Draw ι} {b : List ι} {ε : ℝ}


open Real Filter
open scoped Topology

structure Stage (A : DFA ι (Fin n)) (b : List ι) (B J D M T K M' T' : ℕ)
    (E δ a s : ℝ) : Prop where
  nbig : 1 < n
  many : 0 < J
  freq : 0 ≤ δ
  dense : 16 * (E + 2*((J:ℝ)+1)*D + δ*n) ≤ A.rank b
  blocks : b.length ≤ B
  stable : Stable A (A.fullImage b) B ((n:ℝ)^(-a))
  loss : ∀ v : List ι, v.length ≤ 2*B → A.rank b - (A.act (A.fullImage b) (v ++ b)).card ≤ D
  bound : (D:ℝ) ≤ (n:ℝ)^(1-4*a)
  count : (J+1)*M ≤ M'
  time : T + 3*J*B ≤ T'
  size : (n:ℝ)^s ≤ K
  diameter : 32 * log n / (J:ℝ) ≤ (n:ℝ)^(-a)

variable {S : Sequence.{u}} {a r s t z z' t' μ β : ℝ}

theorem ready (P : CaseASequence S)
    (ha : 0 < a) (hp : 2+9*a ≤ P.D.p) (har : a < r) (hra : r < 2*a)
    (hs : 0 < s) (hβ : s < β) (hz : r + z' < z)
    (ht : P.D.p < t) (ht' : t < t') (hμ : 0 < μ) :
    ∀ᶠ i in atTop, ∃ D : ℕ, Stage (S.A i) (P.q i).B
      (powerBudget (S.n i) (2+3*a)) (powerBudget (S.n i) r) D
      (powerBudget (S.n i) z') (powerBudget (S.n i) t)
      (powerBudget (S.n i) β) (powerBudget (S.n i) z) (powerBudget (S.n i) t')
      ((S.n i:ℝ)^(1-μ)) (P.D.x/2/64) a s := by
  have hx := P.D.pos.trans P.D.drop
  have hα := half_pos hx
  have htime : 0 < t'-(r+(2+3*a)) := by linarith only [hra,ht',ht,hp,ha]
  filter_upwards [P.routed.toCommon.uniform_loss ha,
    P.routed.toCommon.chart_density.eventually (lt_mem_nhds (half_lt_self hx)),
    S.grows.eventually (eventually_gt_atTop 1),
    Pulse.eventually_power S hμ (64/(P.D.x/2)),
    Pulse.eventually_power S ha (128/(P.D.x/2)),
    Pulse.eventually_power S ha 3,
    Pulse.eventually_power S (sub_pos.mpr hz) 2,
    Pulse.eventually_power S (sub_pos.mpr ht') 2,
    Pulse.eventually_power S htime 6,
    Pulse.eventually_power S (sub_pos.mpr hβ) 2,
    log_eventual S ha, log_eventual S (sub_pos.mpr har)]
    with i hb hm hn h₁ h₂ h₃ h₄ h₅ h₆ h₇ hl hj
  have hN := S.real_size_one i
  have hB := hb (2+3*a) (by linarith only [ha]) (by linarith only [ha,hp])
  have hD := hb (2+4*a) (by linarith only [ha]) (by linarith only [ha,hp])
  have hd := hD.upper.trans (rpow_le_rpow_of_exponent_le hN
    (show 1 + (2+4*a) - P.D.p + a ≤ 1-4*a by linarith only [hp]))
  have hM : P.D.x/2 * S.n i ≤ (S.A i).rank (P.q i).B :=
    ((lt_div_iff₀ (S.real_size_pos i)).mp hm).le
  obtain ⟨hJ,hdiam⟩ := trials hN ha hj
  have hlen := hB.toGood.duration.trans hB.fits
  refine ⟨_, hn,hJ, by positivity, measure_room hN hα hM (ha.trans har) hra hd h₁ h₂,
    hlen,stages _ _ hN ha hl,?_,hd,room_lists hN (ha.trans har) h₄,
    room_times hN h₅ h₆,cell_bound hN hs h₇,hdiam⟩
  intro v hv
  refine (S.A i).loss_le_activeLoss (hD.toGood.duration.trans hD.fits) ?_
  rw [List.length_append]
  have hu := room_shift (a:=a) hN h₃
  omega

end Cerny.Marker

