module

public import Cerny.PulseSequenceStep
public import Cerny.PulseSequenceWide

/-!
# Marker amplification (8), (10). Choosing one suffix by its entropy drop
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse.Sequential

open Stat Finset Real
open scoped Classical

variable {ι : Type*} {n K B D : ℕ} {A : DFA ι (Fin n)}
    {X Z H : Finset (Fin n)} {L M : Finset (List ι)}
    {b q : List ι} {R : Draw ι} {r : ℝ}

def separation (A : DFA ι (Fin n)) (X : Finset (Fin n)) (L : Finset (List ι))
    (R : Draw ι) (b q : List ι) (x y : Fin n) : ℝ :=
  Marker.dist A (pattern A X L) R b (A.evalFrom x q) (A.evalFrom y q)

theorem choose_suffix (hz : Z ⊆ A.fullImage b)
    (hr : 0 ≤ r)
    (hs : 16*((sites A b X M K).card + (A.fullImage b \ Z).card +
      (A.fullImage b \ H).card) ≤ A.rank b)
    (hnear : ∀ x, 8*(near Z H (separation A X L R b q) r x).card < K) :
    ∃ i, volume Z (refineColor (pattern A X M)
        (fun x => pattern A X L (A.evalFrom x ((q ++ R.word i) ++ b)))) +
        (A.rank b:ℝ) * r / 4 ≤ volume Z (pattern A X M) := by
  let f := pattern A X M
  let g := fun i x => pattern A X L (A.evalFrom x ((q ++ R.word i) ++ b))
  have ho := spread (f := f) hz hr
    (show ∀ x y, 0 ≤ separation A X L R b q x y from
      fun _ _ => R.law.prob_nonneg _) hs hnear
  have hj : separation A X L R b q = fun x y =>
      R.law.prob (fun i => g i x ≠ g i y) := by
    funext x y
    simp only [separation, Marker.dist, g, DFA.evalFrom_of_append]
  rw [hj] at ho
  obtain ⟨i,hi⟩ := R.law.exists_le_mean (fun i => volume Z (refineColor f (g i)))
  exact ⟨i, (add_le_add hi ho).trans (average_refine Z f R.law g)⟩

theorem advance (hX : X ⊆ A.fullImage b) (hz : Z ⊆ A.fullImage b)
    (hr : 0 ≤ r) (hq : q.length ≤ B) (hw : ∀ i, (R.word i).length ≤ B)
    (hd : ∀ v : List ι, v.length ≤ 2*B →
      A.rank b - (A.act (A.fullImage b) (v++b)).card ≤ D)
    (hM : ∀ v ∈ M, IsReturn b v)
    (hs : 16*((sites A b X M K).card + (A.fullImage b \ Z).card +
      (A.fullImage b \ H).card) ≤ A.rank b)
    (hnear : ∀ x, 8*(near Z H (separation A X L R b q) r x).card < K) :
    ∃ w : List ι, w.length ≤ 2*B ∧
      ∃ Z' ⊆ A.fullImage b, (A.fullImage b \ Z').card ≤ (A.fullImage b \ Z).card + 2*D ∧
      volume Z' (pattern A X (shift L M (w++b))) + (A.rank b:ℝ)*r/4 ≤
        volume Z (pattern A X M) := by
  obtain ⟨i,hi⟩ := choose_suffix hz hr hs hnear
  have hw' : (q ++ R.word i).length ≤ 2*B := by
    rw [List.length_append,two_mul]
    exact Nat.add_le_add hq (hw i)
  obtain ⟨Z',hz',hl,hv⟩ := keep L hX hM hz (returns _ b _ _) (hd _ hw')
  exact ⟨_,hw',Z',hz',hl,(add_le_add hv le_rfl).trans hi⟩

end Cerny.Pulse.Sequential
