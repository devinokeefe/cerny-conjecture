module

public import Cerny.RecordsMarkJump

/-! # G. Finite iteration of the short-list improvement. -/

@[expose] public section
noncomputable section

namespace Cerny.Pulse.Base

open Filter

universe u

variable {S : Sequence.{u}} {P : CaseASequence S} {β g z z' t t' a r s : ℝ}

theorem step (h : Base P β z t') (hβ : 0 < β) (hg : g < 1)
    (hz : z' < z) (ht : P.D.p < t) (ht' : t < t')
    (hgap : g + z' < β + z) (hstep : g - β < (P.D.p-2)/9) :
    Base P g z' t := by
  have hp := P.D.left_lt
  have hroom : max 0 (g-β) < min (z-z') ((P.D.p-2)/9) :=
    max_lt (lt_min (sub_pos.mpr hz) (by linarith only [hp]))
      (lt_min (by linarith only [hgap]) hstep)
  obtain ⟨a,ha₁,ha₂⟩ := exists_between hroom
  obtain ⟨ha,ha'⟩ := max_lt_iff.mp ha₁
  obtain ⟨hz₁,hp'⟩ := lt_min_iff.mp ha₂
  obtain ⟨r,har,hr⟩ := exists_between (lt_min (show a < 2*a by linarith only [ha]) hz₁)
  obtain ⟨hra,hrz⟩ := lt_min_iff.mp hr
  obtain ⟨s,hs,hs'⟩ := exists_between
    (max_lt hβ (show g-a < β by linarith only [ha']))
  exact h.jump ha (by linarith only [hp']) har hra (max_lt_iff.mp hs).1 hs'
    (by linarith only [hrz]) ht ht' hg (by linarith only [(max_lt_iff.mp hs).2])

theorem steps (h : Base P β z t') (hβ : 0 < β) (hg : g < 1)
    (hz : z' < z) (ht : P.D.p < t) (ht' : t < t')
    (hgap : g + z' < β + z) (j : ℕ) (hstep : g-β < (j+1:ℝ)*((P.D.p-2)/9)) :
    Base P g z' t := by
  induction j generalizing β z t' with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul] at hstep
    exact h.step hβ hg hz ht ht' hgap hstep
  | succ j ih =>
    by_cases hd : g - β < (P.D.p-2)/9
    · exact h.step hβ hg hz ht ht' hgap hd
    have hp : 0 < (P.D.p-2)/9 := by linarith only [P.D.left_lt]
    rw [Nat.cast_succ] at hstep
    obtain ⟨c,hlo,hhi⟩ := exists_between
      (max_lt (show β < β + (P.D.p-2)/9 by linarith only [hp])
        (show g-(j+1:ℝ)*((P.D.p-2)/9) < β + (P.D.p-2)/9 by linarith only [hstep]))
    obtain ⟨hbc,hcg⟩ := max_lt_iff.mp hlo
    obtain ⟨x,hx,hx'⟩ := exists_between
      (show g + z' - c < β + z - c by linarith only [hgap])
    obtain ⟨u,hu,hu'⟩ := exists_between ht'
    have h₁ : Base P c x u := h.step hβ (by linarith only [hd,hhi,hg])
      (by linarith only [hx',hbc]) (ht.trans hu) hu'
      (by linarith only [hx']) (by linarith only [hhi])
    exact ih h₁ (hβ.trans hbc) (by linarith only [hx,hhi,hd]) hu
      (by linarith only [hx]) (by linarith only [hcg])

theorem amplify (h : Base P β z t') (hβ : 0 < β) (hg : g < 1)
    (hz : z' < z) (ht : P.D.p < t) (ht' : t < t')
    (hgap : g + z' < β + z) : Base P g z' t := by
  have hp : 0 < (P.D.p-2)/9 := by linarith only [P.D.left_lt]
  obtain ⟨j,hj⟩ := exists_nat_gt ((g-β)/((P.D.p-2)/9))
  rw [div_lt_iff₀ hp] at hj
  exact h.steps hβ hg hz ht ht' hgap j (by linarith only [hj,hp])

open scoped Topology

theorem to_lists (h : Base P g z t) (hz : 0 < z) : Lists P t g := by
  obtain ⟨μ,hμ,hb⟩ := h
  have hx := P.D.pos.trans P.D.drop
  refine ⟨z,hz,Eventually.frequently ?_⟩
  filter_upwards [hb,eventually_power S hμ (3200/(P.D.x/2)),
    P.routed.toCommon.chart_density.eventually (lt_mem_nhds (half_lt_self hx))]
    with i hi hpow hm
  obtain ⟨X,hX,ho,hL⟩ := hi
  have hM : P.D.x/2 * S.n i ≤ (S.A i).rank (P.q i).B :=
    ((lt_div_iff₀ (S.real_size_pos i)).mp hm).le
  have hc := (Marker.rpow_pay (S.real_size_pos i) (half_pos hx) hpow).trans hM
  refine ⟨X,hX,?_,?_⟩
  · exact_mod_cast (mul_le_mul_of_nonneg_left ho
      (by norm_num : (0:ℝ) ≤ 3200)).trans hc
  intro L hl h
  have h₁ := hL L hl h
  exact_mod_cast (show (16:ℝ) * (sites (S.A i) (P.q i).B X L (powerBudget (S.n i) g)).card ≤
      (S.A i).rank (P.q i).B by linarith only [hc,h₁,Real.rpow_nonneg (Nat.cast_nonneg (S.n i)) (1-μ)])

end Cerny.Pulse.Base

