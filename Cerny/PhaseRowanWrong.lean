module

public import Cerny.PhaseRowanRound

/-!
# Rowan. Cost of erroneous integer readings
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Finset

variable {n k : ℕ} {ι : Type*} (A : DFA ι (Fin n)) {u b : ℝ}
    {P : Fin n → ℝ} {Z : Fin n → ℕ}

/-- Integer reading after a deterministic word. -/
def read (v : List ι) (Z : Fin n → ℕ) (x : Fin n) : ℕ :=
  ∑ y, if A.evalFrom y v = x then Z y else 0

theorem read_eq (v : List ι) (Z : Fin n → ℕ) (x : Fin n) :
    (read A v Z x : ℝ) = A.pushRow v (castRow Z) x := by
  simp only [read, castRow, A.pushRow_apply, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

def largeSet (P : Fin n → ℝ) (k : ℕ) :=
  univ.filter fun x => 2 * (k : ℝ) < P x

theorem large_le (hk : 1 ≤ k) (hb : |b - k| ≤ 1 / 10) (P : Fin n → ℝ) :
    ((largeSet P k).card : ℝ) ≤ 2 * ∑ x, max (P x - b) 0 := by
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (largeSet P k)) (fun _ _ _ => mul_nonneg (by norm_num) (le_max_right _ _)))
  have h1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  calc
    _ = ∑ _x ∈ largeSet P k, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      linarith only [h1, (abs_le.mp hb).2, (mem_filter.mp hx).2, le_max_left (P x - b) 0]

theorem rounded_fibre (h : Rounded P k u Z) (v : List ι) {x : Fin n}
    (hx : x ∉ A.act (largeSet P k) v) :
    |A.pushRow v P x - (read A v Z x : ℝ)| ≤ u * A.pushRow v P x := by
  rw [read_eq, A.pushRow_apply, A.pushRow_apply, ← sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y _
  by_cases hy : A.evalFrom y v = x
  · have h₀ : P y ≤ 2 * (k : ℝ) := by
      by_contra! hn
      exact hx (Finset.mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ y, hn⟩, hy⟩)
    simp only [hy, ite_true, castRow]
    exact h.small y h₀
  simp only [hy, ite_false, sub_self, abs_zero, mul_zero, le_refl]

/-- R3.3. A bad integer answer requires either a failed real test
or a fibre containing an oversized input. -/
theorem wrong_le (T : Finset (Fin n)) (hk : 1 ≤ k) (hb : |b - k| ≤ 1 / 10)
    (hu : 0 ≤ u) (hs : 100 * (k : ℝ) * u ≤ 1) (h : Rounded P k u Z) (v : List ι) :
    (∑ x ∈ T, flag (read A v Z x ≠ k)) ≤
      far A T P b k v + 2 * ∑ x, max (P x - b) 0 := by
  let F := T.filter fun x => 1 / (4 * (k : ℝ)) ≤ |A.pushRow v P x / b - 1|
  let M := T.filter fun x => read A v Z x ≠ k
  have hs' : M ⊆ F ∪ A.act (largeSet P k) v := by
    intro x hx
    obtain ⟨ht, hw⟩ := mem_filter.mp hx
    by_cases hu' : x ∈ A.act (largeSet P k) v
    · exact mem_union_right _ hu'
    have hf := rounded_fibre A h v hu'
    exact mem_union_left _ (mem_filter.mpr ⟨ht,
      le_of_not_gt (fun hl => hw (exact_reading hk hb hu hs hl hf))⟩)
  have he : (∑ x ∈ T, flag (read A v Z x ≠ k)) = M.card := by
    rw [show (M.card : ℝ) = ∑ _x ∈ M, (1 : ℝ) by simp]
    unfold M
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hh : read A v Z x ≠ k <;> simp [hh]
  rw [he]
  apply le_trans _ (add_le_add le_rfl (large_le hk hb P))
  change (M.card : ℝ) ≤ (F.card : ℝ) + _
  exact_mod_cast (Finset.card_le_card hs').trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl (A.card_act_le _ _)))

end Cerny.Rowan
