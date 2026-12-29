module

public import Cerny.ThreeMarkerChildren

/-!
# First tree (7)–(9). Surviving labels at regular nodes

At a regular node the three fibre counts sum to three. If all three
are positive then all equal one. Conversely, a one forces three ones
in the absence of an eligible double.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple.Tree

open Stat Diffuse Finset

variable {n : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {Y Z T B₀ : Finset (Fin n)}
    {u v w : List ι} {x : Fin n}

def doubleAt (A : DFA ι (Fin n)) (Y B₀ : Finset (Fin n))
    (w : List ι) (x : Fin n) : Prop :=
  (cell A Y w x).card = 2 ∧ Disjoint (cell A Y w x) B₀

def oneAt (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (w : List ι) (x : Fin n) := (cell A Y w x).card = 1

theorem present (hx : x ∈ A.act Y w) : 1 ≤ (cell A Y w x).card := by
  obtain ⟨y,hy,he⟩ := A.mem_act.mp hx
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,he⟩⟩

theorem present_of_one (ho : oneAt A Y w x) : x ∈ A.act Y w := by
  have ht : 0 < (cell A Y w x).card := by rw [ho]; decide
  obtain ⟨y,hy⟩ := card_pos.mp ht
  exact A.mem_act.mpr ⟨y,mem_filter.mp hy⟩

theorem sum_cells (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (w : List ι) (T : Finset (Fin n)) :
    ∑ x ∈ T, (cell A Y w x).card = (A.hits Y w T).card :=
  sum_card_fiberwise_eq_card_filter _ _ _

theorem ones_of_present (ht : T.card = 3) (he : (A.hits Y w T).card = 3)
    (hp : T ⊆ A.act Y w) : ∀ x ∈ T, oneAt A Y w x := by
  have h : ∀ x ∈ T, 1 ≤ (cell A Y w x).card := fun _ hx => present (hp hx)
  have hu := (sum_eq_sum_iff_of_le h).mp (by rw [sum_cells,he,sum_const,smul_eq_mul,ht])
  exact fun x hx => (hu x hx).symm

theorem ones_of_one (ht : T.card = 3) (he : (A.hits Y w T).card = 3)
    (hr : Disjoint (A.hits Y w T) B₀)
    (hno : ∀ x ∈ T, ¬doubleAt A Y B₀ w x)
    (hx : x ∈ T) (ho : oneAt A Y w x) :
    ∀ y ∈ T, oneAt A Y w y := by
  have h : ∀ y ∈ T, (cell A Y w y).card ≤ 1 := by
    intro y hy
    by_cases hexy : y = x
    · subst y; exact le_of_eq ho
    have hlt : (cell A Y w y).card ≤ 2 := by
      have hpair := sum_le_sum_of_subset (show ({x,y} : Finset (Fin n)) ⊆ T by
        exact insert_subset hx (singleton_subset_iff.mpr hy))
        (f := fun i => (cell A Y w i).card)
      rw [sum_pair (Ne.symm hexy),sum_cells,he] at hpair
      unfold oneAt at ho
      omega
    have hdis : Disjoint (cell A Y w y) B₀ := by
      refine disjoint_left.mpr ?_
      intro z hz hm
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      exact disjoint_left.mp hr (A.mem_hits.mpr ⟨hz, by rw [he]; exact hy⟩) hm
    have : (cell A Y w y).card ≠ 2 := fun h => hno y hy ⟨h,hdis⟩
    omega
  exact (sum_eq_sum_iff_of_le h).mp (by rw [sum_cells,he,sum_const,smul_eq_mul,ht])

theorem survives (hp : T ⊆ A.act Y w)
    (hn : ∀ z ∈ A.hits Y w T, (cell A Y u z).card = 1) :
    T ⊆ A.act Y (u++w) := by
  rw [A.act_append]
  intro x hx
  obtain ⟨y,hy,he⟩ := A.mem_act.mp (hp hx)
  exact A.mem_act.mpr ⟨y,present_of_one (hn y
    (A.mem_hits.mpr ⟨hy,by rw [he]; exact hx⟩)),he⟩

theorem back (hu : A.act Y u ⊆ Y) (hp : T ⊆ A.act Y ((u++w)++v)) :
    T ⊆ A.act Y (w++v) := by
  rw [List.append_assoc,A.act_append] at hp
  exact hp.trans (A.act_mono hu _)

end Cerny.Triple.Tree
