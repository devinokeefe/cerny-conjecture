module

public import Cerny.RecordsTripleProgress

/-! # Ratio three. Finite repetition of the marker estimate. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Marker Filter Pulse Real
open scoped Topology

universe u

variable {S : Sequence.{u}} {P : CaseASequence S} {K : ℕ}
  {f β g a r s t t' z z' c : ℝ}


namespace Available

theorem step (h : Available P f K β z t') (progress : Progress.{u}) (hz' : 0 < z') (hβ : 0 < β) (hg : g < 1)
    (hz : z' < z) (ht : P.D.p < t) (ht' : t < t')
    (hgap : g + z' < β + z) (hstep : g - β < (P.D.p-2)/9) :
    Available P f K g z' t ∧ PulseLists P f K t g := by
  have hp := P.D.left_lt
  have hroom : max 0 (g-β) < min (z-z') ((P.D.p-2)/9) :=
    max_lt (lt_min (sub_pos.mpr hz) (by linarith only [hp]))
      (lt_min (by linarith only [hgap]) hstep)
  obtain ⟨a,ha₁,ha₂⟩ := exists_between hroom
  obtain ⟨ha,ha'⟩ := max_lt_iff.mp ha₁
  obtain ⟨hz₁,hp'⟩ := lt_min_iff.mp ha₂
  obtain ⟨s,hs,hs'⟩ := exists_between
    (max_lt hβ (show g-a < β by linarith only [ha']))
  exact h.jump progress ha (by linarith only [hp']) (max_lt_iff.mp hs).1 hs'
    (by linarith only [hz₁]) hz' ht ht' hg (by linarith only [(max_lt_iff.mp hs).2])

theorem steps (h : Available P f K β z t') (progress : Progress.{u}) (hz' : 0 < z') (hβ : 0 < β) (hg : g < 1)
    (hz : z' < z) (ht : P.D.p < t) (ht' : t < t')
    (hgap : g + z' < β + z) (j : ℕ) (hstep : g-β < (j+1:ℝ)*((P.D.p-2)/9)) :
    Available P f K g z' t ∧ PulseLists P f K t g := by
  induction j generalizing β z t' with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul] at hstep
    exact h.step progress hz' hβ hg hz ht ht' hgap hstep
  | succ j ih =>
    by_cases hd : g - β < (P.D.p-2)/9
    · exact h.step progress hz' hβ hg hz ht ht' hgap hd
    have hp : 0 < (P.D.p-2)/9 := by linarith only [P.D.left_lt]
    rw [Nat.cast_succ] at hstep
    obtain ⟨c,hlo,hhi⟩ := exists_between
      (max_lt (show β < β + (P.D.p-2)/9 by linarith only [hp])
        (show g-(j+1:ℝ)*((P.D.p-2)/9) < β + (P.D.p-2)/9 by linarith only [hstep]))
    obtain ⟨hbc,hcg⟩ := max_lt_iff.mp hlo
    obtain ⟨x,hx,hx'⟩ := exists_between
      (show g + z' - c < β + z - c by linarith only [hgap])
    obtain ⟨u,hu,hu'⟩ := exists_between ht'
    have h₁ : Available P f K c x u := (h.step progress (by linarith only [hx,hhi,hd,hz'] : 0 < x) hβ (by linarith only [hd,hhi,hg])
      (by linarith only [hx',hbc]) (ht.trans hu) hu'
      (by linarith only [hx']) (by linarith only [hhi])).1
    exact ih h₁ (hβ.trans hbc) (by linarith only [hx,hhi,hd]) hu
      (by linarith only [hx]) (by linarith only [hcg])

theorem amplify (h : Available P f K β z t') (progress : Progress.{u}) (hz' : 0 < z') (hβ : 0 < β) (hg : g < 1)
    (hz : z' < z) (ht : P.D.p < t) (ht' : t < t')
    (hgap : g + z' < β + z) : Available P f K g z' t ∧ PulseLists P f K t g := by
  have hp : 0 < (P.D.p-2)/9 := by linarith only [P.D.left_lt]
  obtain ⟨j,hj⟩ := exists_nat_gt ((g-β)/((P.D.p-2)/9))
  rw [div_lt_iff₀ hp] at hj
  exact h.steps progress hz' hβ hg hz ht ht' hgap j (by linarith only [hj,hp])


end Available

theorem amplified (P : CaseASequence S) (progress : Progress.{u}) (h : MarkerBase P) :
    ∃ a β : ℝ, ∃ K : ℕ, 2 < a ∧ a < P.D.p ∧ 0 < β ∧
      ∀ z t u s : ℝ, 0 < z → z < 1 → P.D.p < t → t < u → u+z < 3 →
        0 < s → s < 1 → s < β+z → PulseLists P a K t s := by
  obtain ⟨a,β,c,K,ha,hp,hβ,hc,hb⟩ := h
  refine ⟨a,β,K,ha,hp,hβ,?_⟩
  intro z t u s hz _ ht hu hzt _ hs hgap
  have hx : Available P a K β z u := ⟨c,hc,hb z u hz (ht.trans hu) hzt⟩
  obtain ⟨x,hx₁,hx₂⟩ := exists_between (lt_min hz (sub_pos.mpr hgap))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx₂
  exact (hx.amplify progress hx₁ hβ hs h₁ ht hu (by linarith only [h₂])).2

end Cerny.Triple

