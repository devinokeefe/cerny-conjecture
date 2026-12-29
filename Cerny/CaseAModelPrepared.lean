module

public import Cerny.CaseAModelNumbers

/-! # Preparations for joint interpolation on a fixed sequence -/

public section

namespace Cerny.Model

open Filter Real Pulse Four Rowan

universe u

variable {S : Sequence.{u}}

theorem prepared (P : CaseASequence S) (r : P.PreTwo) : HasPrepared P r := by
  intro ζ hζ hz
  obtain ⟨α,ha,hlive⟩ := eventually_live P r
  obtain ⟨t,ht⟩ := exists_nat_gt (1/(4*ζ))
  rw [div_lt_iff₀ (by positivity : 0 < 4*ζ),mul_comm (t:ℝ)] at ht
  let C := max 1 (1000*(t+1:ℝ)/α)
  have hc : 1000*(t+1:ℝ) ≤ C*α := (div_le_iff₀ ha).mp (le_max_right ..)
  refine ⟨C,α,le_max_left ..,ha,?_⟩
  have h₁ : 0 < r.ξ-6*ζ := by linarith only [hz,hζ]
  have h₂ : 0 < 2*ζ := by positivity
  have h₃ : 0 < 10*r.ξ-10*ζ := by linarith only [hz,hζ]
  filter_upwards [r.all_large r.selector, r.short, hlive, r.first.ready,
    S.size_tendsto.eventually (eventually_gt_atTop 1),
    eventually_power S h₁ 3, eventually_power S h₂ 2,
    eventually_power S h₂ (100*(t+1:ℝ)/α),
    eventually_power S h₃ ((t:ℝ)+1)]
    with i hlarge hb hL hg hn he hf hh hu
  obtain ⟨g,hB,hd,hρ⟩ := hg
  let A := S.A i
  let Y := A.fullImage (r.first.a i)
  have hm : Y.card ≤ S.n i := (Finset.card_le_univ Y).trans_eq (Fintype.card_fin _)
  have hy : α*S.n i ≤ Y.card :=
    hL.trans (Nat.cast_le.mpr (A.card_act_le _ _))
  obtain ⟨hs,hs',hm'⟩ := prep_numbers hn hm ha hy g.nonneg r.small hζ hz hd hρ ht he hf hh
  exact prepare_finite g hlarge hs hs' (prep_length hn.le hζ hz hb hB hu) hL ha hc hm'

end Cerny.Model
