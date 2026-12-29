module

public import Cerny.PulsePower
public import Cerny.PulseFinite

/-!
# G. Realization of the deterministic pulse on the common first chart
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse

open Real Filter
open scoped Topology

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {q : Scale.Point ι}
    {ρ p ε h : ℝ}

theorem setup_of_band (hc : A.StronglyConnected) (hn : 0 < (n:ℝ))
    (b : q.Band A ρ p ε h) (hlarge : 10 ≤ (n:ℝ)^(h - (2+ε)))
    (hs : 800*A.activeLoss q.B (powerBudget n h) ≤ A.rank q.B) :
    ∃ u, Setup A q.B u (powerBudget n h) (A.activeLoss q.B (powerBudget n h)) := by
  have hb := b.toGood.duration.trans b.fits
  have hq := b.toGood.quadratic.trans (b.short.trans b.fits)
  obtain ⟨u, hu, he⟩ := A.activeLoss_realized hb
  refine ⟨u, hc, by omega, hu, he, Nat.cast_pos.mp (b.toGood.positive b.fits),
    hs, ?_⟩
  intro v hv
  have hv' := A.le_activeLoss (B := q.B) (v := v) (H := q.T)
    (by rw [List.length_append]; have := b.select.short; have := b.toGood.quadratic; omega)
  apply (Nat.mul_le_mul_left 100 hv').trans
  have hl : 100*(A.activeLoss q.B q.T:ℝ) ≤ A.activeLoss q.B (powerBudget n h) := by
    calc
      _ = 10*(10*(A.activeLoss q.B q.T:ℝ)) := by ring
      _ ≤ (n:ℝ)^(h-(2+ε)) *
          ((n:ℝ)^(2+ε-h)*A.activeLoss q.B (powerBudget n h)) :=
        mul_le_mul hlarge b.mixer (by positivity) (by positivity)
      _ = _ := by
        rw [← mul_assoc, ← rpow_add hn, sub_add_sub_cancel, sub_self, rpow_zero, one_mul]
  exact_mod_cast hl

variable {S : Sequence.{u}}

theorem eventually_power (S : Sequence.{u}) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ i in atTop, c ≤ (S.n i : ℝ)^a :=
  ((tendsto_rpow_atTop ha).comp S.size_tendsto).eventually (eventually_ge_atTop c)

theorem common_setup (P : CaseASequence S) (hh : 2 < h) (hp : h < P.D.p)
    {s t : ℝ} (hs : P.α h < s) (hs' : s < 1) (ht : h + 1 - P.α h < t) :
    ∀ᶠ i in atTop,
      let H := powerBudget (S.n i) h
      let A := S.A i
      let B := (P.q i).B
      let d := A.activeLoss B H
      (∃ u, Setup A B u H d) ∧ A.rank B * H ≤ d * powerBudget (S.n i) t ∧
      8*d ≤ powerBudget (S.n i) s := by
  obtain ⟨x,hx,hx'⟩ := exists_between (show h+1-t < P.α h by linarith only [ht])
  obtain ⟨y,hy,hy'⟩ := exists_between hs
  obtain ⟨η,hη,hη'⟩ := exists_between (lt_min (sub_pos.mpr hh) (sub_pos.mpr hp))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hη'
  have hl := P.times.loss h
  have hm := P.D.pos.trans P.D.drop
  have hα := half_pos hm
  have ht' : 0 ≤ t := by linarith only [ht, hh, hs, hs']
  filter_upwards [P.routed.toCommon.uniform_loss hη,
    S.size_tendsto.eventually (eventually_gt_atTop 1),
    eventually_power S (by linarith only [h₁] : 0 < h-(2+η)) 10,
    P.routed.toCommon.chart_density.eventually (lt_mem_nhds (half_lt_self hm)),
    hl.eventually (lt_mem_nhds hx'), hl.eventually (gt_mem_nhds hy),
    eventually_power S (by linarith only [hy', hs'] : 0 < 1-y) (800/(P.D.x/2)),
    eventually_power S (by linarith only [hx] : 0 < x + t - (1+h)) 2,
    eventually_power S (sub_pos.mpr hy') 8] with i hb hn hc hd hlow hupp hsp htime hsize
  have b := hb h (by linarith only [h₁]) (by linarith only [h₂])
  have hpos := b.toGood.positive b.fits
  have hlow' := lower_power hn hpos hlow
  have hupp' := upper_power hn hpos hupp
  have hm' : P.D.x/2 * S.n i ≤ (S.A i).rank (P.q i).B :=
    ((lt_div_iff₀ (S.real_size_pos i)).mp hd).le
  have hcard := ((S.A i).rank_le_card (P.q i).B).trans_eq (Fintype.card_fin _)
  exact ⟨setup_of_band (P.D.strict i).1.connected (S.real_size_pos i) b hc
      (pulse_sparse hn.le hα hm' hupp' hsp),
    pulse_room hn.le hcard ht' hlow' htime, pulse_cells hn.le hupp' hsize⟩

end Cerny.Pulse
