module

public import Cerny.ChartTerminal

/-!
# Part 9. Keeping the deterministic terminal within the local rank window

A uniform bound U on rank loss controls the hinge penalty by U.
The resulting optimizer stays within cost p|w| + 2U/3.
-/

@[expose] public section

namespace Cerny.Chart

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    {A : DFA α σ} {R : Finset σ} (d : FiniteLaw Ω) {W : Ω → List α}
    {w v : List α} {p τ U E : ℝ}

/-- 9.1. For each terminal, the deviation bound by averaging integer rows. -/
theorem surplus_defect
    (hloss : ∀ i, (R.card : ℝ) - (A.act R (W i ++ v)).card ≤ U) :
    (∑ y ∈ A.fullImage v, |A.pushRow v (meanCounts A R d W) y - 1|) ≤
      A.rank v - (R.card : ℝ) + 2 * U := by
  have hword (i : Ω) :
      (∑ y ∈ A.fullImage v, |counts A R (W i ++ v) y - 1|) ≤
        A.rank v - (R.card : ℝ) + 2 * U := by
    rw [terminal_defect]
    linarith only [hloss i]
  rw [push_meanCounts]
  refine le_trans ?_ (d.mean_le hword)
  rw [d.mean_sum (A.fullImage v) (fun y i => |counts A R (W i ++ v) y - 1|)]
  apply Finset.sum_le_sum
  intro y _
  have h := d.abs_mean_le (fun i => counts A R (W i ++ v) y - 1)
  rwa [d.mean_sub, d.mean_const] at h

/-- 9.2. The local terminal can be used with all further histories of
cost up to four under the same local loss bound. -/
theorem terminal_surplus (hp : 0 ≤ p) (ht : 0 ≤ τ) (hu : 0 ≤ U)
    (hE : 2 + (U + p * w.length) ≤ E) (hW : ∀ i, p * (W i).length ≤ 1)
    (hloss : ∀ v : List α, p * v.length ≤ U + p * w.length + 4 →
      (A.rank w : ℝ) - A.rank (w ++ v) ≤ U) :
    ∃ t : Terminal A (A.fullImage w) d W τ p E, p * t.ℓ.length ≤ U + p * w.length := by
  let R := A.fullImage w
  let m := meanCounts A R d W
  have hw := mul_nonneg hp (Nat.cast_nonneg (α := ℝ) w.length)
  obtain ⟨ℓ, hℓ, hopt⟩ := exists_terminal_min A hp
    (by linarith only [hu, hw] : 0 ≤ U + p * w.length + 1) τ m
  have hcomp := hopt w (by linarith only [hu])
  have hle : (A.rank ℓ : ℝ) - penalty A τ m ℓ + 3 * (p * ℓ.length) ≤
      R.card + 3 * (p * w.length) := by
    unfold objective at hcomp
    change (A.rank ℓ : ℝ) - penalty A τ m ℓ + 3 * (p * ℓ.length) ≤
      A.rank w + 3 * (p * w.length)
    linarith only [hcomp, penalty_nonneg A τ m w]
  have hrank : (R.card : ℝ) - A.rank ℓ ≤ U :=
    (sub_le_sub_left (Nat.cast_le.mpr (A.rank_append_le_right w ℓ)) _).trans
      (hloss _ (by linarith only [hℓ]))
  have hdef := surplus_defect (R := R) (A := A) (W := W) (v := ℓ) (U := U) d (by
    intro i
    have hi : p * (W i ++ ℓ).length ≤ U + p * w.length + 4 := by
      rw [List.length_append, Nat.cast_add, mul_add]
      linarith only [hW i, hℓ]
    simpa only [R, DFA.rank, DFA.fullImage_append] using hloss _ hi)
  have hpen : penalty A τ m ℓ ≤ U := by
    have hh := penalty_le A ht m ℓ
    unfold m at hh ⊢
    rw [sum_meanCounts] at hh
    linarith only [hh, hdef]
  have heff : p * ℓ.length ≤ p * w.length + 2 * U / 3 := by
    linarith only [hrank, hpen, hle]
  have hlen : p * ℓ.length ≤ U + p * w.length := by linarith only [heff, hu]
  have hall := mul_nonneg hp (Nat.cast_nonneg (α := ℝ) ℓ.length)
  have hupper : (A.rank ℓ : ℝ) - R.card ≤ 3 * (p * w.length) + U := by
    linarith only [hpen, hle, hall]
  refine ⟨⟨ℓ, ?_, ?_, ?_, ?_⟩, hlen⟩
  · linarith only [hlen, hE, hu, hw]
  · apply abs_le.mpr
    change -(3 * E) ≤ (A.rank ℓ : ℝ) - R.card ∧ (A.rank ℓ : ℝ) - R.card ≤ 3 * E
    constructor <;> linarith only [hupper, hrank, hE, hu, hw]
  · exact hdef.trans (by linarith only [hupper, hE, hu, hw])
  · intro u hcost
    have hop := hopt (u ++ ℓ) (by
      rw [List.length_append, Nat.cast_add, mul_add]
      linarith only [hcost, hlen])
    simp only [objective, List.length_append, Nat.cast_add, mul_add] at hop
    have hsub : (A.rank (u ++ ℓ) : ℝ) ≤ A.rank ℓ :=
      Nat.cast_le.mpr (A.rank_append_le_right _ _)
    change penalty A τ m (u ++ ℓ) - penalty A τ m ℓ ≤ 3 * (p * u.length)
    linarith only [hop, hsub]

end Cerny.Chart
