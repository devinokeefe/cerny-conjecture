module

public import Cerny.RatioTwoCommon
public import Cerny.PhaseDiffuseMass
public import Cerny.CorrectionRows

/-!
# Physical ratio two, (2). Readings on retained pairs

Rows are supported on X and bounded below there by c. The exact
pushforward on an adjacent pair measures the sum at its two endpoints.
Every accepted pair satisfies the test for every member of the list.
-/

@[expose] public section
noncomputable section

namespace Cerny.RatioTwo

open Finset Pulse Diffuse

variable {ι : Type*} {n : ℕ} {A : DFA ι (Fin n)} {Y X Z : Finset (Fin n)}
    {p : Fin n → ℝ} {c : ℝ} {w v B : List ι} {L : Finset (List ι)}
    {x y z : Fin n}

theorem pushed_zero (hz : ∀ x ∉ X, p x = 0) (hy : y ∉ A.act X v) :
    A.pushRow v p y = 0 := by
  rw [DFA.pushRow_apply]
  apply sum_eq_zero
  intro x _
  split
  · rename_i h
    exact hz _ (fun hx => hy (A.mem_act.mpr ⟨x,hx,h⟩))
  · rfl

theorem pushed_floor (hc : 0 < c) (hf : ∀ x ∈ X, c ≤ p x)
    (hz : ∀ x ∉ X, p x = 0) (hy : y ∈ A.act X v) :
    c ≤ A.pushRow v p y := by
  obtain ⟨x,hx,he⟩ := A.mem_act.mp hy
  rw [DFA.pushRow_apply]
  apply le_trans _ (single_le_sum (f := fun i => if A.evalFrom i v = y then p i else 0)
    ?_ (mem_univ x))
  · rw [ite_eq_left he]
    exact hf x hx
  intro i _
  split
  · by_cases hi : i ∈ X
    · exact hc.le.trans (hf _ hi)
    exact le_of_eq (hz i hi).symm
  · exact le_rfl

theorem on_pair (h : adjacent A Y w Z x y)
    (hs : ∀ z ∈ Z, (cell A Y w z).card = 2) :
    cell A Y w (A.evalFrom x w) = {x,y} := by
  obtain ⟨hx,hy,hne,he,hm⟩ := h
  symm
  apply eq_of_subset_of_card_le
  · apply insert_subset
    · exact mem_filter.mpr ⟨hx,rfl⟩
    exact singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,he.symm⟩)
  rw [hs _ hm]
  simp [hne]

theorem pair_reading (h : adjacent A Y w Z x y)
    (hs : ∀ z ∈ Z, (cell A Y w z).card = 2)
    (hz : ∀ x ∉ X, p x = 0) (hi : A.act X v ⊆ Y) :
    A.pushRow (v ++ w) p (A.evalFrom x w) = A.pushRow v p x + A.pushRow v p y := by
  rw [DFA.pushRow_append, DFA.pushRow_apply]
  have hu : (∑ i, if A.evalFrom i w = A.evalFrom x w then A.pushRow v p i else 0) =
      ∑ i ∈ cell A Y w (A.evalFrom x w), A.pushRow v p i := by
    rw [cell, sum_filter]
    symm
    apply sum_subset (subset_univ _)
    intro i _ hn
    rw [pushed_zero hz (fun hm => hn (hi hm)), ite_self]
  rw [hu, on_pair h hs, sum_pair h.2.2.1]

def passes (A : DFA ι (Fin n)) (p : Fin n → ℝ) (c : ℝ)
    (L : Finset (List ι)) (w : List ι) (Z : Finset (Fin n)) :=
  Z.filter fun z => ∀ v ∈ L, |A.pushRow (v++w) p z - 1| < c/8

theorem tests (h : adjacent A Y w (passes A p c L w Z) x y)
    (hs : ∀ z ∈ Z, (cell A Y w z).card = 2)
    (hz : ∀ x ∉ X, p x = 0) (hi : A.act X v ⊆ Y) (hv : v ∈ L) :
    |A.pushRow v p x + A.pushRow v p y - 1| < c/8 := by
  obtain ⟨hx,hy,hn,he,hm⟩ := h
  obtain ⟨hm',ht⟩ := mem_filter.mp hm
  rw [← pair_reading (w := w) ⟨hx,hy,hn,he,hm'⟩ hs hz hi]
  exact ht v hv

theorem act_inside (hx : X ⊆ A.fullImage B) (hv : IsReturn B v) :
    A.act X v ⊆ A.fullImage B := by
  rcases hv with rfl | ⟨w,rfl⟩
  · rwa [A.act_nil]
  exact (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset w B)

end Cerny.RatioTwo
