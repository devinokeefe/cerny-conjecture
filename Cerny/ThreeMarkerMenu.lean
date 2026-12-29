module

public import Cerny.CorrectionMask
public import Cerny.RecordsTripleInput

/-!
# First tree (4)–(6). A menu satisfying two kinds of requests

The first requests have to shrink along every branch. Each second
request only needs one successful branch. A weighted average chooses
one outcome with both shrink factors controlled, including empty sets.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple.Menu

open Finset
open scoped Classical

variable {Ω σ : Type*} [Fintype Ω] {U V : Finset σ}
    {p : FiniteLaw Ω} {e : ℝ} {a b : σ → Ω → Prop}

def left (U : Finset σ) (a : σ → Ω → Prop) (i : Ω) : Finset σ :=
  U.filter (fun x => a x i)

theorem cost (h : ∀ x ∈ U, p.prob (a x) ≤ e) :
    p.mean (fun i => ((left U a i).card : ℝ)) ≤ U.card * e := by
  have he : (fun i => ((left U a i).card : ℝ)) =
      (fun i => ∑ x ∈ U, flag (a x i)) := by
    funext i
    rw [Sparse.flag_sum]
    rfl
  rw [he, p.mean_sum U (fun x i => flag (a x i))]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem pick (he : 0 ≤ e) (ha : ∀ x ∈ U, p.prob (a x) ≤ e)
    (hb : ∀ x ∈ V, p.prob (b x) ≤ 4*e) :
    ∃ i : Ω, ((left U a i).card:ℝ) ≤ 5*e*U.card ∧
      ((left V b i).card:ℝ) ≤ 5*e*V.card := by
  let A := fun i => ((left U a i).card:ℝ)
  let B := fun i => ((left V b i).card:ℝ)
  have ha' : p.mean A ≤ U.card * e := cost ha
  have hb' : p.mean B ≤ V.card * (4*e) := cost hb
  by_cases h₁ : U.Nonempty
  swap
  · obtain ⟨i,hi⟩ := p.exists_le_mean B
    refine ⟨i,by simp [not_nonempty_iff_eq_empty.mp h₁,left],
      (hi.trans hb').trans ?_⟩
    linarith only [mul_nonneg he (Nat.cast_nonneg (α := ℝ) V.card)]
  by_cases h₂ : V.Nonempty
  swap
  · obtain ⟨i,hi⟩ := p.exists_le_mean A
    refine ⟨i,(hi.trans ha').trans ?_,by simp [not_nonempty_iff_eq_empty.mp h₂,left]⟩
    linarith only [mul_nonneg he (Nat.cast_nonneg (α := ℝ) U.card)]
  obtain ⟨i,hi⟩ := p.exists_le_mean (fun i => A i * V.card + B i * U.card)
  rw [p.mean_add, p.mean_mul, p.mean_mul] at hi
  have h := hi.trans (add_le_add
    (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg _)))
  refine ⟨i,?_,?_⟩
  · change A i ≤ _
    apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr h₂))
    linarith only [h,mul_nonneg (show 0 ≤ B i from Nat.cast_nonneg _) (Nat.cast_nonneg U.card)]
  · change B i ≤ _
    apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr h₁))
    linarith only [h,mul_nonneg (show 0 ≤ A i from Nat.cast_nonneg _) (Nat.cast_nonneg V.card)]

theorem choose (he : 0 ≤ e) (ha : ∀ x ∈ U, p.prob (a x) ≤ e)
    (hb : ∀ x ∈ V, p.prob (b x) ≤ 4*e) (m : ℕ) :
    ∃ I : Finset Ω, I.card ≤ m ∧ (0 < m → I.Nonempty) ∧
      (∀ i ∈ I, ((left U a i).card:ℝ) ≤ 5*e*U.card) ∧
      ((V.filter fun x => ∀ i ∈ I, b x i).card:ℝ) ≤ (5*e)^m * V.card := by
  induction m generalizing V with
  | zero => exact ⟨∅,by simp⟩
  | succ m ih =>
    obtain ⟨i,h₁,h₂⟩ := pick he ha hb
    obtain ⟨I,hi,_,h₃,h₄⟩ := ih (V := left V b i) (fun x hx => hb _ (mem_filter.mp hx).1)
    refine ⟨insert i I,(card_insert_le _ _).trans (by omega),
      fun _ => insert_nonempty ..,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · exact h₁
      exact h₃ j h
    · have hu : (V.filter fun x => ∀ j ∈ insert i I, b x j) ⊆
          ((left V b i).filter fun x => ∀ j ∈ I, b x j) := by
        intro x hx
        obtain ⟨hx,hu⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hu _ (mem_insert_self _ _)⟩,
          fun j hj => hu _ (mem_insert_of_mem hj)⟩
      rw [pow_succ, mul_assoc]
      exact (Nat.cast_le.mpr (card_le_card hu)).trans
        (h₄.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))

end Cerny.Triple.Menu
