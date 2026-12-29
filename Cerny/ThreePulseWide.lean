module

public import Cerny.ThreePulseStep

/-!
# First tree. A positive fraction of large classes suffices

The bad part consists of the sites lost from Z and classes whose
intersection with the current good sites has dropped below three
quarters. This estimate is relative to c*n.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Pulse Stat Finset
open scoped Classical

universe u

variable {S : Sequence.{u}} {n H d k : ℕ} {ι : Type u}
    {A : DFA ι (Fin n)} {m : Code ι} {X Y Z I : Finset (Fin n)}
    {b v w u q : List ι} {x y : Fin n} {L : Finset (List ι)}

open Pulse.Sequential Real

variable {D T B J K : ℕ} {R Q : Draw ι} {M : Finset (List ι)} {F : Finset (Fin n)}
    {c δ r : ℝ}

theorem large_cost {d : Fin n → Fin n → ℝ}
    (hz : Z ⊆ Y) (hr : 0 ≤ r) (hd : ∀ x y, 0 ≤ d x y)
    (hs : c*n ≤ (m.large A Y M K).card)
    (he : 16*(((Y \ Z).card:ℝ)+(Y \ F).card) ≤ c*n)
    (hnear : ∀ x, 8*(near Z F d r x).card < K) :
    c*n*r/4 ≤ ∑ x ∈ Z, localCost Z (m.colour A Y M) d x := by
  let f := m.colour A Y M
  let V := m.large A Y M K
  let U := (V ∩ Z) \ saturated Y f (Z ∩ F)
  have hs' : V ⊆ Y := filter_subset _ _
  have hu : U ⊆ Z := sdiff_subset.trans inter_subset_right
  have h₁ := saturated_card f Y (Z ∩ F)
  have h₂ : (Y \ (Z ∩ F)).card ≤ (Y \ Z).card + (Y \ F).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x hx
    simp only [mem_union,mem_sdiff,mem_inter] at hx ⊢
    tauto
  have h₃ : (V \ Z).card ≤ (Y \ Z).card :=
    card_le_card (sdiff_subset_sdiff hs' (Subset.refl _))
  have h₄ := card_sdiff_add_card_inter V Z
  have h₅ : (V ∩ Z).card - (saturated Y f (Z ∩ F)).card ≤ U.card := le_card_sdiff _ _
  have hh : (V.card:ℝ) ≤ U.card + 5*(((Y \ Z).card:ℝ)+(Y \ F).card) := by
    exact_mod_cast (show V.card ≤ U.card + 5*((Y \ Z).card+(Y \ F).card) by omega)
  have hp : c*n/2 ≤ U.card := by
    change c*n ≤ (V.card:ℝ) at hs
    linarith only [hh,he,hs,Nat.cast_nonneg (α:=ℝ) U.card]
  have hbound : (U.card:ℝ) * (r/2) ≤ ∑ x ∈ Z, localCost Z f d x := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ =>
      div_nonneg (sum_nonneg fun _ _ => hd _ _) (Nat.cast_nonneg _)))
    apply sum_le_sum
    intro x hx
    obtain ⟨hx',hb⟩ := mem_sdiff.mp hx
    obtain ⟨hv,hz'⟩ := mem_inter.mp hx'
    have hh : (Y.filter fun y => ∀ v ∈ M, m.mark A Y v x ↔ m.mark A Y v y) =
        part Y f (f x) := by
      ext y
      rw [mem_filter,part,mem_filter]
      exact and_congr_right fun _ => Code.eq_colour.symm.trans eq_comm
    have hk := (mem_filter.mp hv).2
    rw [hh] at hk
    exact local_wide hz hr hd hz' hk
      (le_of_not_gt fun h => hb (mem_filter.mpr ⟨hz hz',h⟩)) (hnear x)
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hp hr]) hbound

def distance (m : Code ι) (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (L : Finset (List ι))
    (R : Draw ι) (b q : List ι) (x y : Fin n) : ℝ :=
  Marker.dist A (m.colour A Y L) R b (A.evalFrom x q) (A.evalFrom y q)

theorem choose_pulse (hz : Z ⊆ Y) (hr : 0 ≤ r)
    (hs : c*n ≤ (m.large A Y M K).card)
    (he : 16*(((Y \ Z).card:ℝ)+(Y \ F).card) ≤ c*n)
    (hnear : ∀ x, 8*(near Z F (distance m A Y L R b q) r x).card < K) :
    ∃ i, volume Z (refineColor (m.colour A Y M)
        (fun x => m.colour A Y L (A.evalFrom x ((q ++ R.word i) ++ b)))) +
        c*n*r/4 ≤ volume Z (m.colour A Y M) := by
  let f := m.colour A Y M
  let g := fun i x => m.colour A Y L (A.evalFrom x ((q ++ R.word i) ++ b))
  have ho := large_cost hz hr
    (show ∀ x y, 0 ≤ distance m A Y L R b q x y from fun _ _ => R.law.prob_nonneg _) hs he hnear
  have hj : distance m A Y L R b q = fun x y =>
      R.law.prob (fun i => g i x ≠ g i y) := by
    funext x y
    simp only [distance, Marker.dist, g, DFA.evalFrom_of_append]
  rw [hj] at ho
  obtain ⟨i,hi⟩ := R.law.exists_le_mean (fun i => volume Z (refineColor f (g i)))
  exact ⟨i, (add_le_add hi ho).trans (average_refine Z f R.law g)⟩

end Cerny.Triple
