module

public import Cerny.CodePhysical
public import Cerny.FanSparse

/-!
# Case B, §§6.2 and 7.1. Sparse checks on the physical chart

Sparsity concerns distinct outputs. The exceptional origins charged here
are the nonsingleton fibres on the chart, independently of the terminal
cells and of the particular mask.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    {A : DFA α σ} {X Y R : Finset σ} {ℓ : List α} {W : Ω → List α}
    {d : FiniteLaw Ω} {D K : ℕ} {γ : ℝ}

/-- All states in a specified fibre of a deterministic action. -/
def fibre (A : DFA α σ) (w : List α) (x : σ) : Finset σ :=
  Finset.univ.filter (fun y => A.evalFrom y w = x)

@[simp] theorem mem_fibre {x y : σ} :
    y ∈ fibre A ℓ x ↔ A.evalFrom y ℓ = x := by simp [fibre]

omit [Fintype Ω] [Fintype σ] [DecidableEq σ] in
theorem Cells.joint_contact {ι : Type*} [Fintype ι] {F : Cells Ω σ ι}
    {i : Ω} {x y : σ} (h : F.joint i x y ≠ 0) :
    ∃ t, F.hit i t x ∧ F.hit i t y := by
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro t _
  by_cases hx : F.hit i t x
  · have hy : ¬F.hit i t y := fun hy => hn ⟨t, hx, hy⟩
    simp [hy]
  · simp [hx]

/-- B7.1.5. Remove at most twice the rank loss in origins, making all
remaining distinct-label terminal checks diffuse. -/
theorem SparseLaw.physical
    (h : SparseLaw A d W K γ)
    (hsize : ∀ y ∈ Y, (fibre A ℓ y).card ≤ K)
    (hloss : ∀ i, X.card - (A.act X (W i)).card ≤ D) :
    ∃ E : Ω → Finset σ, (∀ i, (E i).card ≤ 2 * D) ∧
      (Cells.physical A W ℓ Y).SparseAt d X E γ := by
  choose E he hu using fun i => remove_bad_origins X ∅ (fun x => A.evalFrom x (W i))
  have hd (i : Ω) : (E i).card ≤ 2 * D := by
    simpa only [Finset.card_empty, add_zero] using
      (he i).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hloss i)) 0)
  let S := fun x => if A.evalFrom x ℓ ∈ Y then fibre A ℓ (A.evalFrom x ℓ) else ∅
  have hs (x : σ) : (S x).card ≤ K := by
    unfold S
    split
    · rename_i hx
      exact hsize _ hx
    · simp
  refine ⟨E, hd, ?_⟩
  intro x hx y hy hxy
  refine le_trans ?_ (h x y S hs)
  apply d.mean_mono
  intro i
  let F := Cells.physical A W ℓ Y
  by_cases he : x ∈ E i
  · rw [flag_of_false (not_not.mpr he), zero_mul]
    exact flag_nonneg _
  by_cases hj : F.joint i x y = 0
  · rw [hj, mul_zero]
    exact flag_nonneg _
  obtain ⟨t, ht, ht'⟩ := Cells.joint_contact hj
  have ht₁ : A.evalFrom (A.evalFrom x (W i)) ℓ = t.val := by
    rw [← DFA.evalFrom_of_append]
    exact ht
  have ht₂ : A.evalFrom (A.evalFrom y (W i)) ℓ = t.val := by
    rw [← DFA.evalFrom_of_append]
    exact ht'
  have hmem : A.evalFrom y (W i) ∈ S (A.evalFrom x (W i)) := by
    unfold S
    rw [ht₁, ite_eq_left t.property, mem_fibre]
    exact ht₂
  have hn : A.evalFrom x (W i) ≠ A.evalFrom y (W i) :=
    fun heq => hxy (((hu i x hx he).1 y hy heq.symm).symm)
  rw [flag_of_true (And.intro hn hmem), flag_of_true he, one_mul]
  exact F.joint_le_one _ _ _

/-- B6.4.1. Total readings before application of the terminal word can
be written as a sum over one physical fibre. -/
theorem counts_append_fibre (A : DFA α σ) (X : Finset σ)
    (v ℓ : List α) (y : σ) :
    counts A X (v ++ ℓ) y = ∑ x ∈ fibre A ℓ y, counts A X v x := by
  change A.pushRow (v ++ ℓ) _ _ = _
  rw [DFA.pushRow_append, DFA.pushRow_apply, ← Finset.sum_filter]
  rfl

omit [Fintype Ω] in
theorem physical_read_counts (A : DFA α σ) (W : Ω → List α)
    (Y X : Finset σ) (v ℓ : List α) (i : Ω) (t : ↥Y) :
    (Cells.physical A W ℓ Y).read i t (counts A X v) =
      ∑ x ∈ fibre A ℓ t.val, counts A X (v ++ W i) x := by
  rw [Cells.physical_read, ← counts_append_fibre]
  simp only [counts, DFA.pushRow_append]

omit [Fintype Ω] in
theorem physical_read_le {k : ℝ} (hk : 0 ≤ k)
    (hsize : ∀ y ∈ Y, (fibre A ℓ y).card ≤ K)
    {v : List α} {i : Ω} (hcap : ∀ x, counts A X (v ++ W i) x ≤ k)
    (t : ↥Y) :
    (Cells.physical A W ℓ Y).read i t (counts A X v) ≤ K * k := by
  rw [physical_read_counts]
  refine (Finset.sum_le_sum (fun x _ => hcap x)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsize _ t.property)) hk

omit [Fintype Ω] in
theorem physical_read_protected
    (hsize : ∀ y ∈ Y, (fibre A ℓ y).card ≤ K)
    {v : List α} {i : Ω} {T : ℕ}
    (hp : A.Protected R T) (hlen : (v ++ W i).length ≤ T)
    (t : ↥Y) :
    (Cells.physical A W ℓ Y).read i t (counts A R v) ≤ (K : ℝ) := by
  have hcap (x : σ) : counts A R (v ++ W i) x ≤ 1 := by
    rw [counts, push_setRow_of_inj (hp _ hlen)]
    exact (setRow_unit _).le_one _
  simpa using physical_read_le zero_le_one hsize hcap t

end Cerny
