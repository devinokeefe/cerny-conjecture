module

public import Cerny.PulseList
public import Cerny.MarkerMetric
public import Cerny.CorrectionMask

/-!
# Marker amplification (8). A fixed prefix with frequent images

The prefix is selected before all the rounds. A section of it is
injective, with image consisting entirely of frequently visited states.
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse.Sequential

open Finset Real Stat

variable {ι : Type*} {n B D : ℕ} {A : DFA ι (Fin n)}
    {Y : Finset (Fin n)} {Q : Draw ι} {δ : ℝ} {b : List ι}

theorem frequent_draw (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (Q : Draw ι) (hδ : 0 ≤ δ) :
    ∃ j, (((A.act Y (Q.word j)).filter (fun x =>
      Marker.freq A Y Q x x < δ)).card:ℝ) ≤ δ*n := by
  classical
  let R := univ.filter fun x => Marker.freq A Y Q x x < δ
  let f := fun j => (((A.act Y (Q.word j)).filter fun x =>
    Marker.freq A Y Q x x < δ).card:ℝ)
  have he (j) : f j = ∑ x ∈ R, flag (x ∈ A.act Y (Q.word j) ∧ x ∈ A.act Y (Q.word j)) := by
    rw [Sparse.flag_sum]
    have hi : (R.filter fun x => x ∈ A.act Y (Q.word j) ∧ x ∈ A.act Y (Q.word j)) =
        (A.act Y (Q.word j)).filter fun x => Marker.freq A Y Q x x < δ := by
      ext x
      simp only [R, mem_filter, mem_univ, true_and, and_self, and_comm]
    rw [hi]
  obtain ⟨j,hj⟩ := Q.law.exists_le_mean f
  refine ⟨j,hj.trans ?_⟩
  rw [funext he, Q.law.mean_sum R
    (fun x i => flag (x ∈ A.act Y (Q.word i) ∧ x ∈ A.act Y (Q.word i)))]
  apply le_trans (b := ∑ _x ∈ R, δ)
  · apply sum_le_sum
    intro x hx
    exact (show Marker.freq A Y Q x x < δ from (mem_filter.mp hx).2).le
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((card_le_univ R).trans_eq (Fintype.card_fin _))) hδ

theorem fixed_prefix (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (Q : Draw ι) (hδ : 0 ≤ δ) (hb : ∀ j, (Q.word j).length ≤ B)
    (hl : ∀ v : List ι, v.length ≤ 2*B → Y.card - (A.act Y (v++b)).card ≤ D) :
    ∃ q : List ι, q.length ≤ B ∧ ∃ H ⊆ Y, ((Y \ H).card:ℝ) ≤ 2*D+δ*n ∧
      Set.InjOn (fun x => A.evalFrom x q) ↑H ∧
      ∀ x ∈ H, δ ≤ Marker.freq A Y Q (A.evalFrom x q) (A.evalFrom x q) := by
  obtain ⟨j,hj⟩ := frequent_draw A Y Q hδ
  let q := Q.word j
  let g := fun x => A.evalFrom x q
  let R := (A.act Y q).filter fun x => Marker.freq A Y Q x x < δ
  obtain ⟨I,hI,hg⟩ := remove_bad_origins Y R g
  refine ⟨q,hb j,Y \ I,sdiff_subset,?_,?_,?_⟩
  · have h₁ := hl q ((hb j).trans (by omega))
    rw [A.act_append] at h₁
    have h₂ := A.card_act_le (A.act Y q) b
    have h₃ : Y.card - (Y.image g).card ≤ D := by
      change Y.card - (A.act Y q).card ≤ D
      omega
    have h₄ : Y \ (Y \ I) ⊆ I := by
      intro y hy
      obtain ⟨hy,ho⟩ := mem_sdiff.mp hy
      exact Classical.byContradiction fun hn => ho (mem_sdiff.mpr ⟨hy,hn⟩)
    have h₅ : (Y \ (Y \ I)).card ≤ 2*D + R.card :=
      (card_le_card h₄).trans (hI.trans (by omega))
    have h₆ : ((Y \ (Y \ I)).card:ℝ) ≤ 2*D + R.card := by exact_mod_cast h₅
    exact h₆.trans (add_le_add le_rfl hj)
  · intro x hx y hy he
    exact (hg y (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2).1 x (mem_sdiff.mp hx).1 he
  intro x hx
  obtain ⟨hx,hI⟩ := mem_sdiff.mp hx
  exact le_of_not_gt fun h => (hg x hx hI).2
    (mem_filter.mpr ⟨A.mem_act.mpr ⟨x,hx,rfl⟩,h⟩)

end Cerny.Pulse.Sequential
