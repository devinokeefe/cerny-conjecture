module

public import Cerny.RecordsGridIteration

/-!
# S1. A simultaneous return chart

The first iteration controls short losses from the chosen image.
A second iteration from the chosen cut transfers longer losses to
any later horizon in the same plateau. The chosen chart is independent
of all the later horizons in these comparisons.
-/

@[expose] public section

noncomputable section

namespace Cerny.RankGrowth.Grid

universe u

variable {n k i H T : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {s : ℕ → ℕ} {R : ℝ} (z : Grid A s k i H R)

include z

theorem short_loss (hc : A.StronglyConnected) {j : ℕ} (hj : j < k)
    (hT : T = s (j+1))
    (hcut : A.rankR (s j) - A.rankR H ≤ R * (A.rankR T - A.rankR H)) :
    10 * (A.rankR T - A.rankR (2 ^ i * (T + n ^ 2))) ≤ A.rankR T - A.rankR H := by
  let t := 2 ^ i * (T + n ^ 2)
  have hTk : T ≤ s k := hT.trans_le (z.monotone hj le_rfl)
  have ht : T ≤ t := (Nat.le_add_right T _).trans
    (Nat.le_mul_of_pos_left _ (show 0 < 2 ^ i by positivity))
  have hgap := z.gap hTk
  have hs : 64 * (A.rankR (s j) - A.rankR H) ≤ A.rankR H / 2 := by
    have h := A.rankR_antitone (z.monotone (Nat.zero_le j) hj.le)
    linarith only [h, z.small]
  have htime := (z.spacing_time hj).trans_eq hT.symm
  have hb := rank_iteration_one hc z.pos z.iteration hs htime ht (z.carrier hTk)
  have hc' : 10 * (A.rankR (s j) - A.rankR H) * t / H ≤
      (A.rankR T - A.rankR H) / 20 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr z.pos)]
    have hm : 200 * R * (t : ℝ) ≤ H := z.room_at hTk
    linarith only [mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg (α := ℝ) t),
      mul_le_mul_of_nonneg_right hm (show 0 ≤ A.rankR T - A.rankR H by linarith only [hgap])]
  change 10 * (A.rankR T - A.rankR t) ≤ _
  linarith only [hb, hc', hgap]

theorem choose (hc : A.StronglyConnected) :
    ∃ (T : ℕ) (B : List ι), Selected A s k i H T B := by
  obtain ⟨j, hj, hcut⟩ := z.cut
  let T := s (j+1)
  have hleft := z.monotone (Nat.zero_le (j+1)) hj
  have hright : T ≤ s k := z.monotone hj le_rfl
  have hx := z.short_loss hc hj (show T = s (j+1) by rfl) hcut
  obtain ⟨B, hB, hopt⟩ := A.exists_minRank T
  refine ⟨T, B, hleft, hright, hB, Nat.cast_inj.mpr hopt,
    sub_le_sub (A.rankR_antitone hright) le_rfl, hx, ?_, ?_⟩
  · intro H₂ hH₂ hsmall u hu hu'
    have hs : 64 * (A.rankR (s j) - A.rankR H₂) ≤ A.rankR H₂ / 2 := by
      have h := A.rankR_antitone (z.monotone (Nat.zero_le j) hj.le)
      linarith only [h, hsmall]
    have hb := rank_iteration_one hc (z.pos.trans_le hH₂) z.iteration hs
      (z.spacing_time hj) hu hu'
    refine hb.trans (add_le_add le_rfl ?_)
    have hle : A.rankR (s j) - A.rankR H₂ ≤ n :=
      (sub_le_self _ (A.rankR_pos H₂).le).trans (rankR_le A _)
    gcongr
  · intro H₂ hH₂ hsmall u hu hu'
    have hs : 64 * (A.rankR T - A.rankR H₂) ≤ A.rankR H₂ / 2 := by
      have h : A.rankR T ≤ A.rankR (s 0) := A.rankR_antitone hleft
      linarith only [h, hsmall]
    have htime : time (n ^ 2) T i ≤ 2 ^ i * (T + n ^ 2) := by
      rw [time_formula]
      exact Nat.sub_le _ _
    have hb := rank_iteration_one hc (z.pos.trans_le hH₂) z.iteration hs
      htime ((z.carrier hright).trans hu) hu'
    linarith only [hx, hb]

end Cerny.RankGrowth.Grid
