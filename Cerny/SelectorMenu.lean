module

public import Cerny.SelectorColumn
public import Cerny.CorrectionRows
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Case B, Part 3.1. Test menus chosen before the two maps

For every nonempty small fibre, the indistinguishability relation defined
by its whole column orbit is a transition congruence. The class-size
hypothesis makes this relation equality. A single menu of prefixes spans
all rows when applied to any fixed row of nonzero total.
-/

@[expose] public section

noncomputable section

open Module

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} (A : DFA α σ)

/-- A transition congruence defined by all continuations of one column. -/
def testRelation (f : σ → ℝ) : Setoid σ :=
  Setoid.ker (fun x => fun w : List α => A.pullColumn w f x)

theorem testRelation_iff (f : σ → ℝ) (x y : σ) :
    (A.testRelation f).r x y ↔ ∀ w, A.pullColumn w f x = A.pullColumn w f y :=
  funext_iff

theorem testRelation_congr (f : σ → ℝ) : A.IsCongruence (A.testRelation f) := by
  intro x y he a
  rw [testRelation_iff] at he ⊢
  intro w
  exact he (a :: w)

variable [Fintype σ] {β : ℝ}

theorem testRelation_bot (hclass : A.LargeCongruences β) {f : σ → ℝ}
    {F : Finset σ} (hF : F.Nonempty) (hsize : (F.card : ℝ) < β * Fintype.card σ)
    (hf : ∀ x, f x ≠ 0 ↔ x ∈ F) : A.testRelation f = ⊥ := by
  classical
  by_contra hn
  obtain ⟨x, hx⟩ := hF
  let r := A.testRelation f
  have hsub (y : {y : σ // r.r x y}) : y.val ∈ F := by
    have he : f x = f y.val := (A.testRelation_iff f _ _).mp y.property []
    exact (hf _).mp (he ▸ (hf x).mpr hx)
  let g : {y : σ // r.r x y} → ↥F := fun y => ⟨y.val, hsub y⟩
  have hi : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun a : ↥F => a.val) h)
  have hle := Fintype.card_le_of_injective g hi
  rw [Fintype.card_coe] at hle
  exact (not_lt_of_ge ((hclass r (A.testRelation_congr f) hn x).trans
    (Nat.cast_le.mpr hle))) hsize

/-- One short suffix menu separates all ordered pairs of different states. -/
theorem exists_suffix_menu (hclass : A.LargeCongruences β) {f : σ → ℝ}
    {F : Finset σ} (hF : F.Nonempty) (hsize : (F.card : ℝ) < β * Fintype.card σ)
    (hf : ∀ x, f x ≠ 0 ↔ x ∈ F) :
    ∃ S : Finset (List α), S.card ≤ Fintype.card σ ∧
      (∀ s ∈ S, s.length < Fintype.card σ) ∧
      ∀ x y : σ, x ≠ y → ∃ s ∈ S, A.pullColumn s f x ≠ A.pullColumn s f y := by
  obtain ⟨S, hs, hlen, hgen⟩ := A.column_generators f
  refine ⟨S, hs, hlen, ?_⟩
  intro x y hne
  by_contra! hn
  apply hne
  change (⊥ : Setoid σ).r x y
  rw [← A.testRelation_bot hclass hF hsize hf, testRelation_iff]
  intro w
  have hall : ∀ g ∈ Submodule.span ℝ ((fun u => A.pullColumn u f) '' (S : Set _)),
      g x = g y := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨s, hs, rfl⟩ := h
      exact hn s hs
    | zero => rfl
    | add g h _ _ ih jh => simp only [Pi.add_apply, ih, jh]
    | smul a g _ ih => simp only [Pi.smul_apply, ih]
  exact hall _ (hgen w)

variable [DecidableEq σ]

/-- A short matrix menu works for all rows of nonzero total at once. -/
theorem exists_prefix_menu (hc : A.StronglyConnected) (hs : A.Synchronizing) :
    ∃ T : Finset (List α), T.card ≤ Fintype.card σ ^ 2 ∧
      (∀ t ∈ T, t.length < Fintype.card σ) ∧
      ∀ b : σ → ℝ, (∑ x, b x) ≠ 0 →
        Submodule.span ℝ ((fun t => A.pushRow t b) '' (T : Set _)) = ⊤ := by
  obtain ⟨T, ht, hlen, hgen⟩ := Cerny.exists_small_generating_subfamily A.pushRow
    {t | t.length < Fintype.card σ}
  rw [finrank_linearMap, finrank_pi, ← sq] at ht
  refine ⟨T, ht, hlen, ?_⟩
  intro b hb
  let W := Submodule.span ℝ ((fun t => A.pushRow t b) '' (T : Set _))
  have hall : ∀ m ∈ Submodule.span ℝ (A.pushRow '' (T : Set _)), m b ∈ W := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m h =>
      obtain ⟨t, h, rfl⟩ := h
      exact Submodule.subset_span ⟨t, h, rfl⟩
    | zero => exact Submodule.zero_mem W
    | add m n _ _ ih jh => exact W.add_mem ih jh
    | smul a m _ ih => exact W.smul_mem a ih
  apply top_unique
  rw [← A.shortSpan_top hc hs hb]
  apply Submodule.span_le.mpr
  rintro _ ⟨t, h, rfl⟩
  exact hall _ (hgen t h)

end DFA
