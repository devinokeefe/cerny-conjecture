module

public import Cerny.KernelVolume
public import Cerny.PulseSequenceFreq
public import Cerny.PulseSequenceWide

/-!
# Evaluations. The mean cost of distinguishing old classmates
-/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan
open scoped Classical

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {r : Fin n → ℝ} {M : ℕ}

open Real Pulse Pulse.Sequential

theorem projected {d : ℕ} (hn : 1 ≤ (n:ℝ))
    (hi : A.act Y w ⊆ Y) (hd : Y.card - (A.act Y w).card ≤ d) :
    volume Y (eval A Y D) ≤
      volume Y (refineColor (eval A Y D) (fun x => eval A Y D (A.evalFrom x w))) +
        2*d*(log n+1) := by
  let g := fun x => A.evalFrom x w
  obtain ⟨I,hI,hu⟩ := remove_bad_origins Y ∅ g
  rw [card_empty, add_zero] at hI
  have hl : I.card ≤ 2*d := hI.trans (Nat.mul_le_mul_left _ hd)
  let S := Y \ I
  have hs : S ⊆ Y := sdiff_subset
  have hgood (x) (hx : x ∈ S) : UniqueOrigin Y g x :=
    (hu x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).1
  have hinj : Set.InjOn g ↑S := fun _ hx y hy he => hgood y hy _ (hs hx) he
  have hsub : S.image g ⊆ Y := (image_mono g hs).trans hi
  have hcard : (Y \ S.image g).card ≤ 2*d := by
    rw [card_sdiff_of_subset hsub,card_image_iff.mpr hinj]
    have hh : Y.card - I.card ≤ S.card := le_card_sdiff _ _
    omega
  have he := volume_image (a := refineColor (eval A Y D)
    (fun x => eval A Y D (A.evalFrom x w))) (b := eval A Y D) hs hinj
    (fun x hx y hy h => Prod.ext (previous hi (hgood y hy) (hgood x hx) h) h)
  refine (volume_keep _ hsub).trans (add_le_add he ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
    (add_nonneg (log_nonneg hn) zero_le_one)

variable {R : Draw ι} {d : ℕ}

theorem disagreement (hn : 1 ≤ (n:ℝ))
    (hi : ∀ i, A.act Y (w ++ (R.word i ++ b)) ⊆ Y)
    (hd : ∀ i, Y.card - (A.act Y (w ++ (R.word i ++ b))).card ≤ d) :
    (∑ x ∈ Y, localCost Y (eval A Y D) (fun x y =>
      Marker.dist A (eval A Y D) R b (A.evalFrom x w) (A.evalFrom y w)) x) ≤
      2*d*(log n+1) := by
  let g := fun i x => eval A Y D (A.evalFrom x (w ++ (R.word i ++ b)))
  have hh := R.law.le_mean (fun i => projected (D := D) hn (hi i) (hd i))
  rw [R.law.mean_add, R.law.mean_const] at hh
  have h := average_refine Y (eval A Y D) R.law g
  unfold g at h
  simp only [DFA.evalFrom_of_append] at h hh
  unfold Marker.dist
  simp only [DFA.evalFrom_of_append]
  linarith only [h,hh]

end Cerny.Kernel
