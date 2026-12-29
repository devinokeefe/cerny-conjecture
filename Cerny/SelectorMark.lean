module

public import Cerny.RecordsCounts

/-!
# Case B, Part 3.3. One compression step

Apply the row comparison to uniform R and uniform U. Mark states with
output mass at least 1/(2n) from U. A single realization leaves at most
half as many unmarked labels as there were inputs in U. At every later
test, the count of marked origins is bounded by the corresponding count
from R uniformly over short prefixes.
-/

@[expose] public section

namespace DFA

open Cerny

universe u v

variable {α : Type u} {σ : Type v} [DecidableEq σ] [Fintype σ] (A : DFA α σ)

/-- A test on the marked set D is controlled by tests on R. -/
def MarkedBy (R D : Finset σ) (L : ℕ) (q : ℝ) : Prop :=
  ∀ (t : List α) (Y : Finset σ) (M : ℝ),
    (∀ u : List α, u.length ≤ L → ((A.hits R (u ++ t) Y).card : ℝ) ≤ M) →
    q * (R.card : ℝ) * (A.hits D t Y).card ≤ 2 * Fintype.card σ * M

variable {A} {R D : Finset σ} {q : ℝ} {L : ℕ} {Ω : Type*} [Fintype Ω]

theorem marked_of_output_lower (hR : R.Nonempty) (d : FiniteLaw Ω) (W : Ω → List α)
    (hl : ∀ i, (W i).length ≤ L)
    (hdom : ∀ x ∈ D, q / (2 * Fintype.card σ) ≤
      (A.wordLaw d W (FiniteLaw.uniformOn R hR)).wt x) : A.MarkedBy R D L q := by
  intro t Y M hM
  let z := A.wordLaw d W (FiniteLaw.uniformOn R hR)
  let f (x : σ) := flag (A.evalFrom x t ∈ Y)
  have hlow : q / (2 * Fintype.card σ) * (A.hits D t Y).card ≤ z.mean f := by
    rw [← sum_flag_hits, Finset.mul_sum]
    apply (Finset.sum_le_sum (s := D)
      (fun x hx => mul_le_mul_of_nonneg_right (hdom x hx) (flag_nonneg (A.evalFrom x t ∈ Y)))).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun x _ _ => mul_nonneg (z.nonneg x) (flag_nonneg _))
  have hav : d.mean (fun i => ((A.hits R (W i ++ t) Y).card : ℝ)) ≤ M :=
    d.mean_le (fun i => hM _ (hl i))
  unfold z f at hlow
  rw [mean_hits_wordLaw] at hlow
  have hhigh := hlow.trans (mul_le_mul_of_nonneg_left hav (by positivity))
  have hn : 0 < (Fintype.card σ : ℝ) := Nat.cast_pos.mpr A.card_pos
  have hr : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  field_simp at hhigh
  linarith only [hhigh]

theorem exists_few_low_hits {U : Finset σ} (hu : U.Nonempty)
    (d : FiniteLaw Ω) (W : Ω → List α)
    (hlo : ∀ x ∉ D, (A.wordLaw d W (FiniteLaw.uniformOn U hu)).wt x <
      1 / (2 * Fintype.card σ)) :
    ∃ i, 2 * (A.hits U (W i) Dᶜ).card ≤ U.card := by
  let z := A.wordLaw d W (FiniteLaw.uniformOn U hu)
  have hN : 0 < (Fintype.card σ : ℝ) := Nat.cast_pos.mpr A.card_pos
  have hU : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hu)
  have hm : z.mean (fun x => flag (A.evalFrom x [] ∈ Dᶜ)) ≤ 1 / 2 := by
    calc
      _ ≤ ∑ _x : σ, (1 : ℝ) / (2 * Fintype.card σ) := by
        apply Finset.sum_le_sum
        intro x _
        change z.wt x * flag (A.evalFrom x [] ∈ Dᶜ) ≤ _
        by_cases hx : x ∈ D
        · rw [evalFrom_nil, flag_of_false (show x ∉ Dᶜ by simp [hx]), mul_zero]
          positivity
        rw [evalFrom_nil, flag_of_true (Finset.mem_compl.mpr hx), mul_one]
        exact (hlo x hx).le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  unfold z at hm
  rw [mean_hits_wordLaw] at hm
  simp only [List.append_nil] at hm
  obtain ⟨i, hi⟩ := d.exists_le_mean (fun i => ((A.hits U (W i) Dᶜ).card : ℝ))
  have he := (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hU.le)).trans hm
  field_simp at he
  refine ⟨i, ?_⟩
  rw [Nat.mul_comm]
  exact_mod_cast he

/-- Choose one word, a marked set, and a residual set of at most half
the size. Both sets are fixed before all later tests are varied. -/
theorem WordComparison.marking (h : A.WordComparison L q) (hq : 0 ≤ q)
    (hr : R.Nonempty) {U : Finset σ} (hu : U.Nonempty) :
    ∃ v : List α, ∃ D E : Finset σ, v.length ≤ L ∧ A.act U v ⊆ D ∪ E ∧
      2 * E.card ≤ U.card ∧ A.MarkedBy R D L q := by
  obtain ⟨Ω, hΩ, d, W, hl, hdom⟩ := h (FiniteLaw.uniformOn R hr) (FiniteLaw.uniformOn U hu)
  let z := A.wordLaw d W (FiniteLaw.uniformOn U hu)
  let D := Finset.univ.filter (fun x => 1 / (2 * Fintype.card σ) ≤ z.wt x)
  have hm : A.MarkedBy R D L q := by
    apply marked_of_output_lower hr d W hl
    intro x hx
    rw [← mul_one q, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2 hq).trans (hdom x)
  have hlo (x : σ) (hx : x ∉ D) : z.wt x < 1 / (2 * Fintype.card σ) :=
    lt_of_not_ge (fun he => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
  obtain ⟨i, hi⟩ := exists_few_low_hits hu d W hlo
  let E := A.act (A.hits U (W i) Dᶜ) (W i)
  refine ⟨W i, D, E, hl i, ?_, (Nat.mul_le_mul_left 2 (A.card_act_le _ _)).trans hi, hm⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := A.mem_act.mp hx
  by_cases he : A.evalFrom y (W i) ∈ D
  · exact Finset.mem_union_left _ he
  exact Finset.mem_union_right _ (A.mem_act.mpr
    ⟨y, A.mem_hits.mpr ⟨hy, Finset.mem_compl.mpr he⟩, rfl⟩)

end DFA
