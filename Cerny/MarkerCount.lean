module

public import Cerny.MarkerWitness

/-! # G. Summing agreements over a whole ball -/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Stat Finset Filter

universe u v

variable {n : ℕ} {ι : Type u} {σ : Type v} {A : DFA ι (Fin n)}
  {b : List ι} {R : Draw ι} {P : Fin n → σ} {W r : ℝ}

open scoped Classical

theorem flags_card (p : Fin n → Prop) [DecidablePred p] :
    (∑ x, flag (p x)) = ((univ.filter p).card:ℝ) := by
  have heq (x) : flag (p x) = if p x then (1:ℝ) else 0 := by
    by_cases h : p x <;> simp [h]
  simp only [heq, Finset.sum_boole]

theorem agreement (T : R.Ω → Finset (Fin n)) (x : Fin n)
    (hw : W ≤ ((level (dist A P R b x) r).card : ℝ)) (hW : 0 ≤ W) :
    W * (R.law.prob (fun j => x ∈ T j) - r) ≤
    ∑ y, R.law.prob (fun j => x ∈ T j ∧
      P (A.evalFrom x (R.word j ++ b)) = P (A.evalFrom y (R.word j ++ b))) := by
  let E := fun (y : Fin n) (j : R.Ω) =>
    P (A.evalFrom x (R.word j ++ b)) = P (A.evalFrom y (R.word j ++ b))
  let p := R.law.prob fun j => x ∈ T j
  let f := fun y => R.law.prob fun j => x ∈ T j ∧ E y j
  let B := level (dist A P R b x) r
  have hn (y : Fin n) : 0 ≤ f y := R.law.prob_nonneg _
  by_cases hp : p < r
  · exact (mul_nonpos_of_nonneg_of_nonpos hW (sub_nonpos.mpr hp.le)).trans
      (sum_nonneg fun y _ => hn y)
  have h (y : Fin n) (hy : y ∈ B) : p - r ≤ f y := by
    have h₁ : p ≤ R.law.prob (fun j => (x ∈ T j ∧ E y j) ∨ ¬ E y j) :=
      R.law.prob_mono fun j hj => by
        by_cases he : E y j
        · exact Or.inl ⟨hj, he⟩
        · exact Or.inr he
    have h₂ : p ≤ f y + dist A P R b x y := h₁.trans (R.law.prob_or_le _ _)
    exact sub_le_iff_le_add.mpr (h₂.trans (add_le_add le_rfl (mem_level.mp hy)))
  calc
    W * (p - r) ≤ (B.card:ℝ) * (p - r) :=
      mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (le_of_not_gt hp))
    _ = ∑ _ ∈ B, (p - r) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ B, f y := sum_le_sum h
    _ ≤ ∑ y, f y := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hn y)

theorem small_count {Y : Finset (Fin n)} {D : ℝ} {M : ℕ}
    (hY : Y = A.fullImage b)
    (hloss : ∀ j, ((Y.card - (A.act Y (R.word j ++ b)).card : ℕ) : ℝ) ≤ D)
    (hw : ∀ x, W ≤ ((level (dist A P R b x) r).card : ℝ)) (hW : 0 ≤ W) :
    W * ((small Y P M).card - D - n * r) ≤ n * (M : ℝ) := by
  have hs (j : R.Ω) : A.act Y (R.word j ++ b) ⊆ Y := by
    rw [hY]
    exact (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset _ _)
  choose T hcard hcolor using fun j => witnesses P M (hs j)
  let E := fun (x y : Fin n) (j : R.Ω) =>
    P (A.evalFrom x (R.word j ++ b)) = P (A.evalFrom y (R.word j ++ b))
  have h₁ : (small Y P M).card - D ≤ ∑ x, R.law.prob (fun j => x ∈ T j) := by
    unfold FiniteLaw.prob
    rw [← FiniteLaw.mean_sum]
    apply R.law.le_mean
    intro j
    have hc := (Nat.cast_le (α := ℝ)).mpr (hcard j)
    rw [Nat.cast_add] at hc
    have hsum : (∑ x, flag (x ∈ T j)) = ((T j).card:ℝ) := by
      rw [flags_card, show univ.filter (fun x => x ∈ T j) = T j by ext; simp]
    rw [hsum]
    exact sub_le_iff_le_add.mpr (hc.trans (add_le_add le_rfl (hloss j)))
  have h₂ (y : Fin n) :
      (∑ x, R.law.prob (fun j => x ∈ T j ∧ E x y j)) ≤ (M:ℝ) := by
    unfold FiniteLaw.prob
    rw [← FiniteLaw.mean_sum]
    refine R.law.mean_le fun j => ?_
    have ht : univ.filter (fun x => x ∈ T j ∧ E x y j) =
        (T j).filter (fun x => E x y j) := by ext; simp
    have hw' : (∑ x, flag (x ∈ T j ∧ E x y j)) =
        ((univ.filter fun x => x ∈ T j ∧ E x y j).card:ℝ) := flags_card _
    rw [hw', ht]
    exact Nat.cast_le.mpr (hcolor j y)
  calc
    _ ≤ W * ((∑ x, R.law.prob (fun j => x ∈ T j)) - n * r) :=
      mul_le_mul_of_nonneg_left (sub_le_sub h₁ le_rfl) hW
    _ = ∑ x, W * (R.law.prob (fun j => x ∈ T j) - r) := by
      rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ x, ∑ y, R.law.prob (fun j => x ∈ T j ∧ E x y j) :=
      sum_le_sum fun x _ => agreement T x (hw x) hW
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun y _ => h₂ y)

end Cerny.Marker
