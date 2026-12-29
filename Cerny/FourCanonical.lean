module

public import Cerny.FourDirect
public import Cerny.FourDefect

/-!
# Simultaneous counts (40)–(41). Canonical ranks for every subcollection

The name mass counts the rank of projections at the nonsingleton
origins. The image rank of a union of classes can differ from this
mass only by the kernel of the push or the kernel of projection.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module
open scoped Classical

variable {n B H d t s T : ℕ} {ι : Type*}
    {A : DFA ι (Fin n)} {a J D v w : List ι} {Y : Finset (Fin n)}
    {U W : Submodule ℚ (Fin n → ℚ)} {x y : Fin n}

def classSpan (A : DFA ι (Fin n)) (a : List ι) (W U : Submodule ℚ (Fin n → ℚ))
    (s : ℕ) (w : List ι) (T : ℕ) (I : Finset (Names n)) :
    Submodule ℚ (Fin n → ℚ) :=
  joined (classRows A a W U s w T) I

def classRank (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι)
    (W U : Submodule ℚ (Fin n → ℚ)) (s : ℕ) (w : List ι) (T : ℕ) (i : Names n) : ℕ :=
  projRank (Submodule.span ℚ (classRows A a W U s w T i)) (multi A Y w)

theorem classSpan_le (A : DFA ι (Fin n)) (a : List ι) (W U : Submodule ℚ (Fin n → ℚ))
    (s : ℕ) (w : List ι) (T : ℕ) (I : Finset (Names n)) :
    classSpan A a W U s w T I ≤ W := by
  apply Submodule.span_le.mpr
  rintro b ⟨_,_,hb,_⟩
  exact hb.1.mem

theorem classSpan_all (A : DFA ι (Fin n)) (a : List ι) (W U : Submodule ℚ (Fin n → ℚ))
    (s : ℕ) (w : List ι) (T : ℕ) :
    classSpan A a W U s w T univ = Submodule.span ℚ (source A W U s w) := by
  unfold classSpan joined
  congr 1
  ext b
  constructor
  · rintro ⟨_,_,hb,_⟩
    exact hb
  · exact fun hb => ⟨_,mem_univ _,hb,rfl⟩

variable (u : Detector A Y a W U J B d t)
    (q : Generated W U s) (hw : W ≤ null ℚ A Y D) (z : Cancels A Y D H)
    (hroom : w.length + T + n + a.length + J.length ≤ 2*H)
include u q hw z hroom

theorem canonical_add (I : Finset (Names n)) :
    projRank (classSpan A a W U s w T I) (multi A Y w) =
      ∑ i ∈ I, classRank A Y a W U s w T i :=
  projRank_joined _ (fun _ hx _ _ => unique_class u q hw z hroom hx) I

theorem canonical_compare (I : Finset (Names n)) :
    let r := ∑ i ∈ I, classRank A Y a W U s w T i
    let k := finrank ℚ ((classSpan A a W U s w T I).map (push ℚ A w))
    r ≤ k + defect W (push ℚ A w) ∧
      k ≤ r + (finrank ℚ W - projRank W (multi A Y w)) := by
  dsimp only
  rw [← canonical_add u q hw z hroom I]
  let V := classSpan A a W U s w T I
  have hl : V ≤ W := classSpan_le ..
  have hd := defect_mono hl (push ℚ A w)
  have hr := defect_add V (push ℚ A w)
  constructor
  · exact (projRank_le V _).trans (hr.symm.trans_le (add_le_add le_rfl hd))
  · exact (Submodule.finrank_map_le _ V).trans (projRank_loss hl _)

theorem canonical_total (hW : ∀ b ∈ W, push ℚ A w b ∈ W)
    (hU : ∀ b ∈ U, push ℚ A w b ∈ U) :
    let r := ∑ i, classRank A Y a W U s w T i
    r ≤ finrank ℚ W ∧ finrank ℚ W ≤
      r + (finrank ℚ W - projRank W (multi A Y w)) +
        finrank ℚ U + defect W (push ℚ A w) := by
  dsimp only
  constructor
  · rw [← canonical_add u q hw z hroom]
    exact (projRank_le _ _).trans (Submodule.finrank_mono (classSpan_le ..))
  have h := (canonical_compare u q hw z hroom univ).2
  rw [classSpan_all] at h
  exact (source_dim q hW hU).trans (add_le_add (add_le_add h le_rfl) le_rfl)

end Cerny.Four
