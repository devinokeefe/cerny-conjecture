module

public import Cerny.FourAfter

/-!
# Simultaneous counts (41). Rank marginal on transported names

For the identity excursion the projected ranks coarsen exactly. For
an arbitrary excursion their pushforward differs on each event by
at most one global rank error.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module
open scoped Classical

variable {n B H d t s T H' : ℕ} {ι : Type*}
    {A : DFA ι (Fin n)} {a J D w g : List ι} {Y : Finset (Fin n)}
    {U W : Submodule ℚ (Fin n → ℚ)} {b : Fin n → ℚ}

theorem classSpan_identity (h : H' ≤ T) (I : Finset (Names n)) :
    classSpan A a W U s w T (inverse (translate A a [] H') I) =
      classSpan A a W U s w H' I := by
  unfold classSpan joined
  congr 1
  ext b
  have hcoarse := translate_name (U:=U) (A:=A) (a:=a)
    (show ([] : List ι).length + H' ≤ T by simpa using h) (push ℚ A w b)
  rw [push_nil] at hcoarse
  simp only [Set.mem_ofPred_eq,inverse,mem_filter,mem_univ,true_and,classRows]
  constructor
  · rintro ⟨i,hi,hb,rfl⟩
    exact ⟨_,hcoarse ▸ hi,hb,rfl⟩
  · rintro ⟨i,hi,hb,rfl⟩
    exact ⟨_,hcoarse.symm ▸ hi,hb,rfl⟩

variable (u : Detector A Y a W U J B d t)
    (q : Generated W U s) (hw : W ≤ null ℚ A Y D) (z : Cancels A Y D H)
    (hroom : w.length + T + n + a.length + J.length ≤ 2*H)
include u q hw z hroom

theorem canonical_coarse (h : H' ≤ T) (I : Finset (Names n)) :
    (∑ i ∈ inverse (translate A a [] H') I, classRank A Y a W U s w T i) =
      ∑ i ∈ I, classRank A Y a W U s w H' i := by
  have hs : w.length + H' + n + a.length + J.length ≤ 2*H := by omega
  rw [← canonical_add u q hw z hroom,← canonical_add u q hw z hs,classSpan_identity h]

theorem canonical_mass (h : H' ≤ T) :
    (∑ i, classRank A Y a W U s w T i) = ∑ i, classRank A Y a W U s w H' i := by
  have hs : w.length + H' + n + a.length + J.length ≤ 2*H := by omega
  rw [← canonical_add u q hw z hroom,← canonical_add u q hw z hs,
    classSpan_all,classSpan_all]

theorem canonical_marginal (ha : ∃ v, w = v++a)
    (hg : g = [] ∨ ∃ v, g = v++(a++w)) (hl : g.length + H' ≤ T) (I : Finset (Names n)) :
    (∑ i ∈ inverse (translate A a g H') I, classRank A Y a W U s w T i) ≤
      (∑ i ∈ I, classRank A Y a W U s w H' i) +
      ((finrank ℚ W - projRank W (multi A Y w)) + defect W (push ℚ A w) +
       defect W (push ℚ A g) + finrank ℚ U) := by
  have hs : w.length + H' + n + a.length + J.length ≤ 2*H := by omega
  let L := inverse (translate A a g H') I
  let V := classOutput A a W U s w T L
  let V' := classOutput A a W U s w H' I
  have h₁ : (∑ i ∈ L, classRank A Y a W U s w T i) ≤
      finrank ℚ V + defect W (push ℚ A w) :=
    (canonical_compare u q hw z hroom L).1
  have h₂ : finrank ℚ V' ≤
      (∑ i ∈ I, classRank A Y a W U s w H' i) +
       (finrank ℚ W - projRank W (multi A Y w)) :=
    (canonical_compare u q hw z hs I).2
  have h₃ : V.map (push ℚ A g) ≤ V' ⊔ U := classOutput_push u q ha hg hl I
  have h₄ := Submodule.finrank_mono h₃
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq V' U
  have h₆ := defect_mono (show V ≤ W from classOutput_le ..) (push ℚ A g)
  have h₇ := defect_add V (push ℚ A g)
  unfold L at h₁
  omega

end Cerny.Four
