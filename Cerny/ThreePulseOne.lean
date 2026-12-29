module

public import Cerny.ThreePulseInput

/-!
# First tree. Transport through a singleton and comparison with raw counts
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Finset Filter Pulse Stat
open scoped Classical

universe u

variable {S : Sequence.{u}} {n H d k : ℕ} {ι : Type u}
    {A : DFA ι (Fin n)} {m : Code ι} {X Y Z I : Finset (Fin n)}
    {b v w u q : List ι} {x y : Fin n} {L : Finset (List ι)}

open Diffuse _root_.Cerny.Triple.Tree

def singles (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (w : List ι) :=
  Y.filter fun x => oneAt A Y w x

theorem singleton (hx : x ∈ Y) (hu : UniqueOrigin Y (fun z => A.evalFrom z w) x) :
    oneAt A Y w (A.evalFrom x w) := by
  apply card_eq_one.mpr
  refine ⟨x,?_⟩
  ext z
  simp only [cell,mem_filter,mem_singleton]
  exact ⟨fun h => hu z h.1 h.2, by rintro rfl; exact ⟨hx,rfl⟩⟩

theorem one_shift (hi : A.act Y v ⊆ Y)
    (hu : UniqueOrigin Y (fun z => A.evalFrom z w) x) :
    oneAt A Y (v++w) (A.evalFrom x w) ↔ oneAt A Y v x := by
  have he : cell A Y (v++w) (A.evalFrom x w) = cell A Y v x := by
    ext z
    simp only [cell,mem_filter,DFA.evalFrom_of_append]
    exact and_congr_right (fun hz => ⟨hu _ (hi (A.mem_act.mpr ⟨z,hz,rfl⟩)),
      fun h => by rw [h]⟩)
  rw [oneAt,oneAt,he]

theorem mark_shift (hm : ∀ u ∈ m.words, A.act Y u ⊆ Y)
    (hi : A.act Y v ⊆ Y) (hu : UniqueOrigin Y (fun z => A.evalFrom z w) x) :
    m.mark A Y (v++w) (A.evalFrom x w) ↔ m.mark A Y v x := by
  apply m.congr
  intro u hu'
  rw [← List.append_assoc]
  apply one_shift _ hu
  rw [DFA.act_append]
  exact (A.act_mono (hm u hu') _).trans hi

theorem unchanged (hi : A.act Y v ⊆ Y)
    (hx : x ∉ A.act (Y \ singles A Y v) w) :
    oneAt A Y (v++w) x ↔ oneAt A Y w x := by
  have he : cell A Y (v++w) x = A.hits Y v (cell A Y w x) := by
    ext z
    simp only [cell,mem_filter,DFA.mem_hits,DFA.evalFrom_of_append]
    exact and_congr_right (fun hz => (and_iff_right (hi (A.mem_act.mpr ⟨z,hz,rfl⟩))).symm)
  have hs (y) (hy : y ∈ cell A Y w x) : (cell A Y v y).card = 1 := by
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    by_contra hn
    exact hx (A.mem_act.mpr ⟨y,mem_sdiff.mpr ⟨hy,fun h => hn (mem_filter.mp h).2⟩,he⟩)
  rw [oneAt,oneAt,he,← sum_cells,sum_congr rfl hs,sum_const,smul_eq_mul,mul_one]

theorem single_loss (hi : A.act Y w ⊆ Y) :
    (Y \ singles A Y w).card ≤ 2*(Y.card-(A.act Y w).card) := by
  obtain ⟨I,hI,hg⟩ := remove_bad_origins Y ∅ (fun z => A.evalFrom z w)
  let V := Y \ I
  have hsub : V ⊆ Y := sdiff_subset
  have h (x) (hx : x ∈ V) : UniqueOrigin Y (fun z => A.evalFrom z w) x :=
    (hg _ (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).1
  have hi' : Set.InjOn (fun z => A.evalFrom z w) ↑V :=
    fun _ hx y hy he => h y hy _ (hsub hx) he
  have ht : A.act V w ⊆ singles A Y w := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := A.mem_act.mp hy
    exact mem_filter.mpr ⟨hi (A.mem_act.mpr ⟨z,hsub hz,rfl⟩),singleton (hsub hz) (h z hz)⟩
  have hc := card_le_card ht
  rw [(A.card_act_eq_iff V w).mpr hi'] at hc
  rw [card_sdiff_of_subset (show singles A Y w ⊆ Y from filter_subset _ _)]
  rw [card_empty,add_zero] at hI
  change I.card ≤ 2*(Y.card-(A.act Y w).card) at hI
  have hh : Y.card-I.card ≤ V.card := le_card_sdiff _ _
  omega

end Cerny.Triple
