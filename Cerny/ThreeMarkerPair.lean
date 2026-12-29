module

public import Cerny.ThreeMarkerEvent

/-!
# First tree (10). Paying for a short list using the pair law

For a fixed first endpoint, a set of R possible second endpoints
costs at most R times the entry bound. In particular this estimate
applies off the set of large joint marker classes.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple.Incidence

open Finset Stat Diffuse _root_.Cerny.Triple.Tree
open scoped Classical

variable {n H R : ℕ} {ι : Type*} {Ω : Type} [Fintype Ω]
    {A : DFA ι (Fin n)} {Y Z T : Finset (Fin n)}
    {ρ ρ' : Fin n → ℝ} {e M E : ℝ} {D : List ι}
    {x y : Fin n} {p : FiniteLaw Ω} {C : Ω → Finset (Finset (Fin n))}
    {m : Code ι} {L : Finset (List ι)}

def common (C : Finset (Finset (Fin n))) (x y : Fin n) : Prop :=
  x ≠ y ∧ ∃ T ∈ C, x ∈ T ∧ y ∈ T

variable (t : Terminal A Y D ρ ρ' p C H M E e)
include t

theorem common_prob (he : 0 ≤ e) (hx : x ∈ Y) (y : Fin n) :
    p.prob (fun i => common (C i) x y) ≤ e := by
  by_cases hy : y ∈ Y ∧ x ≠ y
  · exact (p.prob_mono (fun i h => h.2)).trans (t.pair x hx y hy.1 hy.2)
  apply le_trans _ he
  apply p.mean_le
  intro i
  apply le_of_eq
  apply flag_of_false
  rintro ⟨hn,T,ht,_,hy'⟩
  exact hy ⟨t.mem i T ht hy',hn⟩

theorem short_pairs (he : 0 ≤ e) (hx : x ∈ Y)
    (V : Finset (Fin n)) (hV : V.card ≤ R) (f : Fin n → Fin n) :
    p.prob (fun i => ∃ y ∈ V, common (C i) x (f y)) ≤ R * e := by
  apply le_trans (p.prob_exists_le_sum V (fun y i => common (C i) x (f y)))
  apply le_trans (b := ∑ _y ∈ V, e)
  · exact sum_le_sum fun i _ => common_prob t he hx _
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hV) he

theorem agree_bound (he : 0 ≤ e) (hx : x ∈ Y) (m : Code ι) (L : Finset (List ι)) (R : ℕ) :
    p.prob (fun i => Agree A Y m L (C i) x) ≤
      flag (x ∈ m.large A Y L R) + R * e := by
  by_cases h : x ∈ m.large A Y L R
  · rw [flag_of_true h]
    exact (p.prob_le_one _).trans (le_add_of_nonneg_right (by positivity))
  rw [flag_of_false h,zero_add]
  let V := Y.filter fun y => ∀ v ∈ L, m.mark A Y v x ↔ m.mark A Y v y
  have hV : V.card ≤ R := le_of_not_gt fun hl => h (mem_filter.mpr ⟨hx,hl⟩)
  apply le_trans _ (short_pairs t he hx V hV id)
  apply p.prob_mono
  rintro i ⟨T,ht,hx',hs⟩
  have hne : (T.erase x).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem hx', t.card i T ht]
    decide)
  obtain ⟨y,hy⟩ := hne
  obtain ⟨hne,hy'⟩ := mem_erase.mp hy
  refine ⟨y,mem_filter.mpr ⟨t.mem i T ht hy',?_⟩,Ne.symm hne,T,ht,hx',hy'⟩
  intro v hv
  exact ⟨fun h => hs v hv ⟨x,hx',h⟩ y hy',fun h => hs v hv ⟨y,hy',h⟩ x hx'⟩

end Cerny.Triple.Incidence
