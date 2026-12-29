module

public import Cerny.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.Choose

/-!
# Case B, Parts 2 and 3.1. A short spanning menu of columns

A single column's orbit span stabilizes after words shorter than the
number of states. For several initial columns the combined span still
has a generating subfamily of size at most the number of states. Neither
strong connectivity nor synchronization is needed here.
-/

@[expose] public section

noncomputable section

open Module

namespace Cerny

/-- A menu consists of indices of the original vectors, retaining all
constraints imposed on those indices. -/
theorem exists_small_generating_subfamily {ι V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (f : ι → V) (T : Set ι) :
    ∃ s : Finset ι, s.card ≤ finrank ℝ V ∧
      (∀ i ∈ s, i ∈ T) ∧ ∀ i ∈ T, f i ∈ Submodule.span ℝ (f '' (s : Set ι)) := by
  classical
  obtain ⟨t, ht, hcard, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (f '' T)
  have hrep (v : ↥t) : ∃ i ∈ T, f i = v.val := ht v.property
  choose g hg he using hrep
  let s := t.attach.image g
  refine ⟨s, ?_, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_attach, hcard]
    exact Submodule.finrank_le _
  · intro i hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    exact hg v
  intro i hi
  have hmem : f i ∈ Submodule.span ℝ (t : Set V) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_image_of_mem f hi)
  refine Submodule.span_mono ?_ hmem
  intro v hv
  let x : ↥t := ⟨v, hv⟩
  exact ⟨g x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ x, rfl⟩, he x⟩

end Cerny

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} (A : DFA α σ)

/-- Left action of a word on a real test column. -/
def pullColumn (w : List α) : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) where
  toFun f x := f (A.evalFrom x w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullColumn_apply (w : List α) (f : σ → ℝ) (x : σ) :
    A.pullColumn w f x = f (A.evalFrom x w) := rfl

@[simp] theorem pullColumn_nil (f : σ → ℝ) : A.pullColumn [] f = f := rfl

theorem pullColumn_append (w v : List α) (f : σ → ℝ) :
    A.pullColumn (w ++ v) f = A.pullColumn w (A.pullColumn v f) := by
  funext x
  simp only [pullColumn_apply, evalFrom_of_append]

def shortColumns (f : σ → ℝ) (t : ℕ) : Set (σ → ℝ) :=
  {v | ∃ w : List α, w.length < t ∧ A.pullColumn w f = v}

def shortColumnSpan (f : σ → ℝ) (t : ℕ) : Submodule ℝ (σ → ℝ) :=
  Submodule.span ℝ (A.shortColumns f t)

theorem mem_shortColumnSpan (f : σ → ℝ) {t : ℕ} (w : List α) (h : w.length < t) :
    A.pullColumn w f ∈ A.shortColumnSpan f t :=
  Submodule.subset_span (s := A.shortColumns f t) ⟨w, h, rfl⟩

theorem shortColumnSpan_mono (f : σ → ℝ) : Monotone (A.shortColumnSpan f) := by
  intro s t h
  apply Submodule.span_mono
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans_le h, rfl⟩

theorem pullColumn_mem_of_stable {f : σ → ℝ} {t : ℕ}
    (he : A.shortColumnSpan f (t + 1) ≤ A.shortColumnSpan f t) (w : List α) :
    A.pullColumn w f ∈ A.shortColumnSpan f t := by
  have hc (a : α) : A.shortColumnSpan f t ≤
      (A.shortColumnSpan f t).comap (A.pullColumn [a]) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change A.pullColumn [a] (A.pullColumn v f) ∈ A.shortColumnSpan f t
    rw [← pullColumn_append]
    exact he (A.mem_shortColumnSpan _ _ (by simpa using hv))
  induction w with
  | nil => exact he (A.mem_shortColumnSpan _ _ (by simp))
  | cons a w ih =>
    rw [show a :: w = [a] ++ w from rfl, pullColumn_append]
    exact hc a ih

variable [Fintype σ]

theorem pullColumn_mem_shortColumnSpan (f : σ → ℝ) (w : List α) :
    A.pullColumn w f ∈ A.shortColumnSpan f (Fintype.card σ) := by
  have hdim (t : ℕ) (h : A.pullColumn w f ∉ A.shortColumnSpan f t) :
      t ≤ finrank ℝ (A.shortColumnSpan f t) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hm := A.shortColumnSpan_mono f (Nat.le_succ t)
      have hl : A.shortColumnSpan f t < A.shortColumnSpan f (t + 1) :=
        lt_of_le_not_ge hm (fun he => h (hm (A.pullColumn_mem_of_stable he w)))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih fun hi => h (hm hi))
        (Submodule.finrank_lt_finrank_of_lt hl))
  by_contra hn
  have hne : A.shortColumnSpan f (Fintype.card σ) ≠ ⊤ := by
    intro he
    rw [he] at hn
    simp at hn
  have hlt := Submodule.finrank_lt hne
  rw [finrank_pi] at hlt
  exact (not_lt_of_ge (hdim _ hn)) hlt

/-- Part 2. A common short menu for all requested seed columns. -/
theorem mixed_column_generators (Y : Finset σ) (f : σ → σ → ℝ) :
    ∃ S : Finset (List α × σ), S.card ≤ Fintype.card σ ∧
      (∀ p ∈ S, p.1.length < Fintype.card σ ∧ p.2 ∈ Y) ∧
      ∀ y ∈ Y, ∀ w : List α, A.pullColumn w (f y) ∈ Submodule.span ℝ
        ((fun p : List α × σ => A.pullColumn p.1 (f p.2)) '' (S : Set _)) := by
  let F (p : List α × σ) := A.pullColumn p.1 (f p.2)
  let T : Set (List α × σ) := {p | p.1.length < Fintype.card σ ∧ p.2 ∈ Y}
  obtain ⟨S, hcard, hs, hgen⟩ := Cerny.exists_small_generating_subfamily F T
  rw [finrank_pi] at hcard
  refine ⟨S, hcard, hs, ?_⟩
  intro y hy w
  have hsub : A.shortColumnSpan (f y) (Fintype.card σ) ≤
      Submodule.span ℝ (F '' (S : Set _)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact hgen (v, y) ⟨hv, hy⟩
  exact hsub (A.pullColumn_mem_shortColumnSpan _ w)

/-- Part 3.1. One menu for a single test column. -/
theorem column_generators (f : σ → ℝ) :
    ∃ S : Finset (List α), S.card ≤ Fintype.card σ ∧
      (∀ w ∈ S, w.length < Fintype.card σ) ∧
      ∀ w : List α, A.pullColumn w f ∈ Submodule.span ℝ
        ((fun u => A.pullColumn u f) '' (S : Set _)) := by
  let F (w : List α) := A.pullColumn w f
  let T : Set (List α) := {w | w.length < Fintype.card σ}
  obtain ⟨S, hcard, hs, hgen⟩ := Cerny.exists_small_generating_subfamily F T
  rw [finrank_pi] at hcard
  refine ⟨S, hcard, hs, ?_⟩
  intro w
  have hsub : A.shortColumnSpan f (Fintype.card σ) ≤
      Submodule.span ℝ (F '' (S : Set _)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact hgen v hv
  exact hsub (A.pullColumn_mem_shortColumnSpan _ w)

end DFA
