module

public import Cerny.ThreeMarkerResult
public import Cerny.KernelSpace

/-!
# Selector pulses (7)–(8). The single remaining antecedent

If two of a triple's three antecedents are above a fixed label x, the
last one has a prescribed evaluation on every supported null row. This
prescription depends on the incoming word and x, not on the triple.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple.Incidence

open Finset Stat Diffuse _root_.Cerny.Triple.Tree
open scoped Classical

variable {n K B : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {Y Z T B₀ : Finset (Fin n)}
    {G : Draw ι} {ρ ρ' r : Fin n → ℝ} {e d : ℝ} {h v w u D : List ι}
    {x y z : Fin n}

def address (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (D w : List ι)
    (x y : Fin n) : Prop :=
  ∀ r ∈ Kernel.space A Y D, r y + A.pushRow w r x = 0

theorem sum_hit (hr : r ∈ Kernel.space A Y D) (w : List ι) (T : Finset (Fin n)) :
    ∑ x ∈ T, A.pushRow w r x = ∑ x ∈ A.hits Y w T, r x := by
  simp only [DFA.pushRow_apply]
  rw [sum_comm, DFA.hits, sum_filter]
  have h : ∑ i, ∑ x ∈ T, (if A.evalFrom i w = x then r i else 0) =
      ∑ i ∈ Y, ∑ x ∈ T, (if A.evalFrom i w = x then r i else 0) := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp [Kernel.zero hr hi]
  rw [h]
  simp

theorem two_after (ha : A.act Y u ⊆ Y)
    (hx : (cell A Y w x).card = 2)
    (hp : ∀ y ∈ cell A Y w x, (cell A Y u y).card = 1) :
    (cell A Y (u++w) x).card = 2 := by
  have he : A.hits Y u (cell A Y w x) = cell A Y (u++w) x := by
    ext i
    simp only [DFA.mem_hits,cell,mem_filter,DFA.evalFrom_of_append]
    exact and_congr_right fun hi => and_iff_right (ha (A.mem_act.mpr ⟨i,hi,rfl⟩))
  rw [← he, ← sum_cells, sum_congr rfl hp, sum_const,smul_eq_mul,hx]

theorem prescribed (hw : A.act Y w ⊆ Y) (hx : x ∈ T)
    (ht : T = cell A Y (v++D) z)
    (h₂ : (cell A Y w x).card = 2) (h₃ : (A.hits Y w T).card = 3) :
    ∃ y ∈ Y, A.evalFrom y w ≠ x ∧ A.evalFrom y w ∈ T ∧ address A Y D w x y := by
  have hcount : (A.hits Y w (T.erase x)).card = 1 := by
    have he := sum_erase_add _ (fun i => (cell A Y w i).card) hx
    rw [sum_cells, sum_cells, h₂, h₃] at he
    omega
  obtain ⟨y,hy⟩ := card_eq_one.mp hcount
  have hi : y ∈ A.hits Y w (T.erase x) := by rw [hy]; exact mem_singleton_self _
  obtain ⟨hm,hj⟩ := A.mem_hits.mp hi
  refine ⟨y,hm,(mem_erase.mp hj).1,(mem_erase.mp hj).2,?_⟩
  intro r hr
  have he := sum_erase_add _ (A.pushRow w r) hx
  rw [sum_hit hr,hy,sum_singleton,Kernel.consistent hr hw ht] at he
  exact he

def list (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (D : List ι) (R : ℕ)
    (w : List ι) (x : Fin n) :=
  Y.filter fun y => y ∉ Kernel.wide A Y D R ∧ address A Y D w x y

theorem list_card (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (D : List ι) (R : ℕ)
    (w : List ι) (x : Fin n) : (list A Y D R w x).card ≤ R := by
  by_cases hp : (list A Y D R w x).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hp,card_empty]; exact Nat.zero_le _
  obtain ⟨y,hy⟩ := hp
  obtain ⟨hm,hw,ha⟩ := mem_filter.mp hy
  apply le_trans (b := (Y.filter fun z =>
    ∀ r ∈ Kernel.space A Y D, r y = r z).card)
  · apply card_le_card
    intro z hz
    obtain ⟨hn,_,hb⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hn,fun r hr => ?_⟩
    linarith only [ha r hr,hb r hr]
  exact le_of_not_gt fun h => hw (Kernel.mem_wide.mpr ⟨hm,h⟩)

end Cerny.Triple.Incidence
