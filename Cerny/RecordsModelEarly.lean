module

public import Cerny.RecordsModelScale
public import Cerny.FourTransferScale
public import Cerny.RecordsStopChoices

/-! # Early loss and the ordered bound on the selected chart -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Model Rowan Finset Module

universe u

variable {n d B H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y X Z T : Finset (Fin n)}
    {a v w h D : List ι} {L R : Draw ι} {ε δ E c π : ℝ}
    {W U : Submodule ℚ (Fin n → ℚ)}

open Filter
open scoped Topology

variable {ξ ζ ρ : ℝ} {S : Sequence.{u}}

theorem early_size (P : CaseASequence S) (r : P.PreTwo)
    (hζ : 0 < ζ) (hq : r.q < 2-ζ/2) :
    ∀ᶠ i in atTop,
      10*((S.A i).rank (r.first.a i) -
        (S.A i).minRank (powerBudget (S.n i) (2-ζ/2)) + 1) ≤ (S.A i).rank (r.first.a i) := by
  have hr := r.interval.regular hq (by linarith only [hζ])
  have hp := r.positive
  filter_upwards [hr.tendsto_budget.eventually
    (lt_mem_nhds (show 99/100*r.x < r.x by linarith only [hp])),
    r.first.density.eventually (gt_mem_nhds (show r.x < 101/100*r.x by linarith only [hp])),
    r.first.density.eventually (lt_mem_nhds (half_lt_self hp)),
    S.size_tendsto.eventually (eventually_gt_atTop (100/r.x))] with i hlo hhi hx hn
  let R := (S.A i).rank (r.first.a i)
  let m := (S.A i).minRank (powerBudget (S.n i) (2-ζ/2))
  have hs := S.real_size_pos i
  have hv : 99/100*r.x*S.n i < (m:ℝ) := (lt_div_iff₀ hs).mp hlo
  have hu : (R:ℝ) < 101/100*r.x*S.n i := (div_lt_iff₀ hs).mp hhi
  have hl : r.x/2*S.n i < (R:ℝ) := (lt_div_iff₀ hs).mp hx
  have ht : 100 < S.n i * r.x := (div_lt_iff₀ hp).mp hn
  have h₁ : 10*(R+1) ≤ R + 10*m := by
    exact_mod_cast (show 10*((R:ℝ)+1) ≤ R + 10*(m:ℝ) by linarith only [ht,hl,hu,hv])
  have h₂ : 10 ≤ R := by
    exact_mod_cast (show 10 ≤ (R:ℝ) by linarith only [hl,ht])
  change 10*(R-m+1) ≤ R
  omega

theorem early_loss (P : CaseASequence S) (r : P.PreTwo)
    (hζ : 0 < ζ) (hu : 40*ζ ≤ r.ξ) (hq : r.q < 2-ζ/2) :
    ∀ᶠ i in atTop, ∀ v : List (S.Letter i), v.length ≤ powerBudget (S.n i) (2-6*ζ) →
      (↑((S.A i).rank (r.first.a i) -
        ((S.A i).act ((S.A i).fullImage (r.first.a i)) v).card):ℝ) ≤ (S.n i:ℝ)^(1-4*ζ) := by
  filter_upwards [early_size P r hζ hq, r.first.ready, r.short,
    Pulse.eventually_power S (half_pos hζ) 80] with i hs hi hb hg
  obtain ⟨g,hB,hd,hρ⟩ := hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pre_bounds (S.real_size_one i) hζ hu hB hb hd g.nonneg hρ
  intro v hv
  obtain ⟨hf,he,hk⟩ := replay_fits (A:=S.A i) (S.real_size_one i) hζ
    (hu.trans (by linarith only [r.small])) hg h₁ h₂ h₃ h₄ g.nonneg hv
  exact loss_by_replay g _ hs hf he hk

theorem ordered (hst : ScaledTransfer.{u}) (P : CaseASequence S) (r : P.PreTwo)
    {p γ : ℝ} (hp : P.SmallReturns p γ)
    (hζ : 0 < ζ) (hu : 40*ζ ≤ r.ξ) (hq : r.q < 2-ζ/2) (hγ : 40*ζ ≤ γ) :
    ∀ᶠ i in atTop, Real.log (((S.A i).orderedReturns (r.first.a i) ((S.n i)^2)).card:ℝ) ≤
      (S.n i:ℝ)^(1-ζ) := by
  have hx := P.D.pos.trans P.D.drop
  have hw : 100*ζ ≤ 1 := by linarith only [hu,r.small]
  filter_upwards [early_loss P r hζ hu hq, hp.bound, r.first.ready, r.short,
    Cerny.Short.eventual_pair P (half_pos hζ) (by linarith only [hw]),
    S.grows.eventually (hst hζ hw (half_pos hx)), Pulse.eventually_power S
      (show 0 < p-2 by linarith only [hp.left]) 4,
    P.routed.chart_density.eventually (lt_mem_nhds (half_lt_self hx))]
    with i hf hsm hg hs hpc ht hh hx'
  obtain ⟨g,hB,hd,hρ⟩ := hg
  have hn := S.real_size_pos i
  have hn' := S.real_size_one i
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pre_bounds hn' hζ hu hB hs hd g.nonneg hρ
  have he := Real.rpow_le_rpow_of_exponent_le hn'
    (show 1-γ ≤ 1-40*ζ by linarith only [hγ])
  apply ht g ((lt_div_iff₀ hn).mp hx').le h₃ h₄ hpc _
    (hsm.1.trans he) (fun v hv => (hsm.2 v hv).trans he) hf
  have hl : powerBudget (S.n i) (2-6*ζ) ≤ (S.n i)^2 := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_pow]
    exact (powerBudget_le _).trans ((Real.rpow_le_rpow_of_exponent_le hn'
      (show 2-6*ζ ≤ 2 by linarith only [hζ])).trans_eq (Real.rpow_two _))
  have hk : 4*(S.n i)^2 ≤ powerBudget (S.n i) p := by
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,← Real.rpow_two]
    exact Marker.rpow_factor hn hh
  omega

end Cerny.Four

