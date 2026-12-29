module

public import Cerny.RecordsComparison
public import Mathlib.Tactic.FieldSimp

/-!
# Part 1.5. Counting lemmas for the rank product

A word's nonsingleton fibres determine a subset D of an input set. The
other inputs have distinct outputs outside the image of D. For any test
set, the count of origins entering it is bounded by the number of its
distinct later outputs plus the total rank loss.
-/

@[expose] public section

namespace DFA

open Cerny

universe u v

variable {α : Type u} {σ : Type v} [DecidableEq σ] (A : DFA α σ)

/-- Origins from S entering D after w. -/
def hits (S : Finset σ) (w : List α) (D : Finset σ) : Finset σ :=
  S.filter (fun x => A.evalFrom x w ∈ D)

@[simp] theorem mem_hits {S D : Finset σ} {w : List α} {x : σ} :
    x ∈ A.hits S w D ↔ x ∈ S ∧ A.evalFrom x w ∈ D := Finset.mem_filter

theorem exists_collision_subset (S : Finset σ) (w : List α) :
    ∃ D ⊆ S, (S \ D).card + (A.act D w).card = (A.act S w).card ∧
      2 * (A.act D w).card ≤ D.card := by
  classical
  let f (x : σ) := A.evalFrom x w
  let D := S.filter (fun x => ∃ y ∈ S, x ≠ y ∧ f x = f y)
  have hd : D ⊆ S := Finset.filter_subset _ _
  have hu (x : σ) (hx : x ∈ S \ D) (y : σ) (hy : y ∈ S) (he : f x = f y) : x = y := by
    by_contra hn
    have hx' := Finset.mem_sdiff.mp hx
    exact hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, y, hy, hn, he⟩)
  have hi : Set.InjOn f ↑(S \ D) := by
    intro x hx y hy
    exact hu x hx y (Finset.mem_sdiff.mp hy).1
  have hdis : Disjoint ((S \ D).image f) (D.image f) := by
    apply Finset.disjoint_left.mpr
    intro z h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h2
    exact (Finset.mem_sdiff.mp hx).2 ((hu x hx y (hd hy) he.symm).symm ▸ hy)
  refine ⟨D, hd, ?_, ?_⟩
  · change (S \ D).card + (D.image f).card = (S.image f).card
    rw [← Finset.card_image_of_injOn hi, ← Finset.card_union_of_disjoint hdis,
      ← Finset.image_union, Finset.sdiff_union_of_subset hd]
  have hmany (z : σ) (hz : z ∈ D.image f) : 2 ≤ (D.filter (fun x => f x = z)).card := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx', y, hy, hne, he⟩ := Finset.mem_filter.mp hx
    have hy' : y ∈ D := Finset.mem_filter.mpr ⟨hy, x, hx', hne.symm, he.symm⟩
    exact Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩,
      y, Finset.mem_filter.mpr ⟨hy', he.symm⟩, hne⟩
  calc
    2 * (A.act D w).card = ∑ _z ∈ D.image f, 2 := by simp [act, f, Nat.mul_comm]
    _ ≤ ∑ z ∈ D.image f, (D.filter (fun x => f x = z)).card := Finset.sum_le_sum hmany
    _ = D.card := (Finset.card_eq_sum_card_image f D).symm

theorem card_hits_add_card_act_le (S D : Finset σ) (v w : List α) :
    (A.hits S v D).card + (A.act S (v ++ w)).card ≤ S.card + (A.act D w).card := by
  let H := A.hits S v D
  have hh : H ⊆ S := Finset.filter_subset _ _
  have hu : A.act S (v ++ w) ⊆ A.act (S \ H) (v ++ w) ∪ A.act D w := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := A.mem_act.mp hy
    by_cases he : x ∈ H
    · apply Finset.mem_union_right
      rw [evalFrom_of_append]
      exact A.mem_act.mpr ⟨_, (A.mem_hits.mp he).2, rfl⟩
    · exact Finset.mem_union_left _ (A.mem_act.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, he⟩, rfl⟩)
  have hle := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  have h1 := A.card_act_le (S \ H) (v ++ w)
  have h2 := Finset.card_sdiff_add_card_eq_card hh
  change H.card + _ ≤ _
  omega

theorem card_two_sources_le (X Z E D : Finset σ) (b v : List α)
    (hX : X ⊆ A.act Z b ∪ E) (hret : A.act X v ⊆ X) :
    (A.act X v).card ≤ (X \ D).card + (A.hits Z (b ++ v) D).card + (A.hits E v D).card := by
  let H := A.hits Z (b ++ v) D
  let K := A.hits E v D
  have hu : A.act X v ⊆ ((X \ D) ∪ A.act H (b ++ v)) ∪ A.act K v := by
    intro y hy
    by_cases hd : y ∈ D
    · obtain ⟨x, hx, rfl⟩ := A.mem_act.mp hy
      rcases Finset.mem_union.mp (hX hx) with hb | he
      · obtain ⟨z, hz, rfl⟩ := A.mem_act.mp hb
        rw [← evalFrom_of_append] at hd ⊢
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (A.mem_act.mpr ⟨z, A.mem_hits.mpr ⟨hz, hd⟩, rfl⟩))
      · exact Finset.mem_union_right _ (A.mem_act.mpr ⟨x, A.mem_hits.mpr ⟨he, hd⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hret hy, hd⟩))
  apply (Finset.card_le_card hu).trans
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add le_rfl (A.card_act_le H _))) (A.card_act_le K v)

theorem sum_flag_hits (S D : Finset σ) (w : List α) :
    ∑ x ∈ S, flag (A.evalFrom x w ∈ D) = ((A.hits S w D).card : ℝ) := by
  calc
    _ = ∑ x ∈ S, if A.evalFrom x w ∈ D then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : A.evalFrom x w ∈ D <;> simp [h, flag]
    _ = _ := by rw [← Finset.sum_filter]; simp [hits]

variable [Fintype σ]

theorem mean_hits_wordLaw {Ω : Type*} [Fintype Ω] (d : FiniteLaw Ω)
    (V : Ω → List α) (S D : Finset σ) (hs : S.Nonempty) (b : List α) :
    (A.wordLaw d V (FiniteLaw.uniformOn S hs)).mean (fun y => flag (A.evalFrom y b ∈ D)) =
      (S.card : ℝ)⁻¹ * d.mean (fun i => ((A.hits S (V i ++ b) D).card : ℝ)) := by
  rw [mean_wordLaw]
  simp_rw [FiniteLaw.mean_uniformOn, ← evalFrom_of_append, sum_flag_hits]
  exact d.mul_mean _ _

/-- A single comparison word suffices for a fixed test set and suffix. -/
theorem WordComparison.select_hits {A : DFA α σ} {L : ℕ} (h : A.WordComparison L (1 / 2))
    (Z E D : Finset σ) (hz : Z.Nonempty) (b : List α) :
    ∃ v : List α, v.length ≤ L ∧
      (Z.card : ℝ) * (A.hits E (v ++ b) D).card ≤
        2 * E.card * (A.hits Z (v ++ b) D).card := by
  rcases E.eq_empty_or_nonempty with rfl | he
  · exact ⟨[], Nat.zero_le _, by simp [hits]⟩
  obtain ⟨Ω, hΩ, d, V, hl, hdom⟩ := h (FiniteLaw.uniformOn Z hz) (FiniteLaw.uniformOn E he)
  let f (y : σ) := flag (A.evalFrom y b ∈ D)
  have ht : (1 / 2 : ℝ) * (A.wordLaw d V (FiniteLaw.uniformOn E he)).mean f ≤
      (A.wordLaw d V (FiniteLaw.uniformOn Z hz)).mean f := by
    rw [FiniteLaw.mean, FiniteLaw.mean, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdom y) (flag_nonneg _)
  unfold f at ht
  rw [mean_hits_wordLaw, mean_hits_wordLaw] at ht
  have hZ : 0 < (Z.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hz
  have hE : 0 < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr he
  let a (i : Ω) := ((A.hits E (V i ++ b) D).card : ℝ)
  let c (i : Ω) := ((A.hits Z (V i ++ b) D).card : ℝ)
  have hmul : (Z.card : ℝ) * d.mean a ≤ 2 * E.card * d.mean c := by
    change (1 / 2 : ℝ) * ((E.card : ℝ)⁻¹ * d.mean a) ≤ (Z.card : ℝ)⁻¹ * d.mean c at ht
    field_simp at ht
    linarith
  obtain ⟨i, hi⟩ := d.exists_le_mean (fun j => Z.card * a j - 2 * E.card * c j)
  rw [FiniteLaw.mean_sub, FiniteLaw.mul_mean, FiniteLaw.mul_mean] at hi
  exact ⟨V i, hl i, sub_nonpos.mp (hi.trans (sub_nonpos.mpr hmul))⟩

end DFA
