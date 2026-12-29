module

public import Cerny.SelectorPrivate
public import Cerny.SelectorMenu
public import Cerny.CorrectionAssemble

/-!
# Case B, Part 3.1. Reading a pair of maps by a pair of short words

The two menus depend on the private suffix and the label being tested.
For fixed menus, the input row and the two maps may be chosen arbitrarily.
On a protected input set, different real readings are opposite occupancies.
-/

@[expose] public section

noncomputable section

open Cerny

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ] (A : DFA α σ)

/-- Preimage of a single point under a word. -/
def wordFibre (b : List α) (p : σ) : Finset σ :=
  Finset.univ.filter fun x => A.evalFrom x b = p

@[simp] theorem mem_wordFibre {b : List α} {p x : σ} :
    x ∈ A.wordFibre b p ↔ A.evalFrom x b = p := by
  simp [wordFibre]

theorem wordFibre_nonempty {b : List α} {p : σ} :
    (A.wordFibre b p).Nonempty ↔ p ∈ A.fullImage b := by
  simp [Finset.Nonempty]

structure HitMenu (b : List α) (p : σ) where
  T : Finset (List α)
  S : Finset (List α)
  cardT : T.card ≤ Fintype.card σ ^ 2
  cardS : S.card ≤ Fintype.card σ
  lenT : ∀ t ∈ T, t.length < Fintype.card σ
  lenS : ∀ s ∈ S, s.length < Fintype.card σ
  separate : ∀ a : σ → ℝ, (∑ x, a x) ≠ 0 → ∀ v w : List α,
    (∃ x, A.evalFrom x v ≠ A.evalFrom x w) → ∃ t ∈ T, ∃ s ∈ S,
      A.pushRow (t ++ v ++ s ++ b) a p ≠ A.pushRow (t ++ w ++ s ++ b) a p

theorem exists_hitMenu (hc : A.StronglyConnected) (hs : A.Synchronizing)
    {β : ℝ} (hl : A.LargeCongruences β) {b : List α} {p : σ} (hp : p ∈ A.fullImage b)
    (hsize : ((A.wordFibre b p).card : ℝ) < β * Fintype.card σ) :
    Nonempty (A.HitMenu b p) := by
  obtain ⟨T, ht, hlenT, htgen⟩ := A.exists_prefix_menu hc hs
  let f := setRow (A.wordFibre b p)
  have hf (x : σ) : f x ≠ 0 ↔ x ∈ A.wordFibre b p := by simp [f, setRow]
  obtain ⟨S, hS, hlenS, hsep⟩ := A.exists_suffix_menu hl
    (A.wordFibre_nonempty.mpr hp) hsize hf
  refine ⟨⟨T, S, ht, hS, hlenT, hlenS, ?_⟩⟩
  intro a ha v w hdiff
  obtain ⟨x, hx⟩ := hdiff
  obtain ⟨s, hmem, hne⟩ := hsep _ _ hx
  by_contra! hn
  have hall (r : σ → ℝ) :
      A.pushRow (v ++ s ++ b) r p = A.pushRow (w ++ s ++ b) r p := by
    have hr : r ∈ Submodule.span ℝ ((fun t => A.pushRow t a) '' (T : Set _)) := by
      rw [htgen _ ha]
      exact Submodule.mem_top
    induction hr using Submodule.span_induction with
    | mem r h =>
      obtain ⟨t, ht, rfl⟩ := h
      simpa only [pushRow_append] using hn t ht s hmem
    | zero => simp
    | add u v _ _ ih jh => simp only [map_add, Pi.add_apply, ih, jh]
    | smul c u _ ih => simp only [map_smul, Pi.smul_apply, ih]
  apply hne
  simpa only [pushRow_single, Pi.single_apply, pullColumn_apply, f, setRow, mem_wordFibre,
    evalFrom_of_append, eq_comm] using hall (Pi.single x 1)

/-- When both full words fit the protection budget, the two occupancies
differ. The row U and the distinct maps are quantified after the menus. -/
theorem HitMenu.occupancy {A : DFA α σ} {b : List α} {p : σ}
    (M : A.HitMenu b p) {U : Finset σ} (hu : U.Nonempty)
    {L : ℕ} (hprot : A.Protected U L) {v w : List α}
    (hdiff : ∃ x, A.evalFrom x v ≠ A.evalFrom x w)
    (hv : 2 * Fintype.card σ + v.length + b.length ≤ L)
    (hw : 2 * Fintype.card σ + w.length + b.length ≤ L) :
    ∃ t ∈ M.T, ∃ s ∈ M.S,
      ¬ (p ∈ A.act U (t ++ v ++ s ++ b) ↔ p ∈ A.act U (t ++ w ++ s ++ b)) := by
  have hsum : (∑ x, setRow U x) ≠ 0 := by
    rw [sum_setRow]
    exact (Nat.cast_pos.mpr (Finset.card_pos.mpr hu) : (0 : ℝ) < U.card).ne'
  obtain ⟨t, ht, s, hs, hne⟩ := M.separate _ hsum v w hdiff
  have ht' := M.lenT t ht
  have hs' := M.lenS s hs
  refine ⟨t, ht, s, hs, ?_⟩
  intro he
  apply hne
  rw [push_setRow_of_inj (hprot (t ++ v ++ s ++ b) (by simp only [List.length_append]; omega)),
    push_setRow_of_inj (hprot (t ++ w ++ s ++ b) (by simp only [List.length_append]; omega))]
  simp only [setRow, he]

end DFA
