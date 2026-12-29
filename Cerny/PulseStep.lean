module

public import Cerny.PulsePlace
public import Cerny.PulseCuts

/-!
# G, marker rank (13). One deterministic pulse

The exceptional origins are selected before the comparison word.
New absences outside the exceptional cells are then paid for by
distinct singletons of the previous suffix.
-/

@[expose] public section

namespace Cerny.Pulse

open Finset

variable {ι κ : Type*} [DecidableEq κ] {n H d : ℕ} {A : DFA ι (Fin n)}
    {B u T : List ι} {Y S I D : Finset (Fin n)}

theorem lost_card (A : DFA ι (Fin n)) (Y S : Finset (Fin n)) (t : List ι) :
    (A.act Y t \ A.act S t).card ≤ (Y \ S).card := by
  apply le_trans _ (A.card_act_le (Y \ S) t)
  apply card_le_card
  intro y hy
  obtain ⟨h, hn⟩ := mem_sdiff.mp hy
  obtain ⟨x, hx, rfl⟩ := A.mem_act.mp h
  exact A.mem_act.mpr ⟨x, mem_sdiff.mpr
    ⟨hx, fun h => hn (A.mem_act.mpr ⟨x, h, rfl⟩)⟩, rfl⟩

theorem new_card (hs : S ⊆ Y)
    (h : ∀ x ∈ Y, x ∉ I →
      UniqueOrigin Y (fun y => A.evalFrom y T) x ∧ A.evalFrom x T ∉ D) :
    ((Y \ S) \ I).card ≤ ((A.act Y T \ A.act S T) \ D).card := by
  let P := (Y \ S) \ I
  have hp : P ⊆ Y := sdiff_subset.trans sdiff_subset
  have he (x) (hx : x ∈ P) := h x (hp hx) (mem_sdiff.mp hx).2
  have hinj : Set.InjOn (fun y => A.evalFrom y T) ↑P :=
    fun x hx y hy heq => (he y hy).1 x (hp hx) heq
  rw [← card_image_iff.mpr hinj]
  apply card_le_card
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨A.mem_act.mpr ⟨x, hp hx, rfl⟩, ?_⟩, (he x hx).2⟩
  intro hm
  obtain ⟨z, hz, hz'⟩ := A.mem_act.mp hm
  exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 ((he x hx).1 z (hs hz) hz' ▸ hz)

theorem step_gain (f : Fin n → κ) (hs : S ⊆ Y)
    (ht : A.act Y T ⊆ Y)
    (h : ∀ x ∈ Y, x ∉ I →
      UniqueOrigin Y (fun y => A.evalFrom y T) x ∧
        A.evalFrom x T ∉ bad Y f (A.act Y T) d)
    (hsize : d ≤ (Y \ S).card)
    (hupper : 100*(Y \ S).card ≤ 101*d)
    (hcost : 100*((Y \ S) ∩ I).card ≤ 23*d) :
    2 * cuts Y f (A.act Y T) + d ≤ 2 * cuts Y f (A.act S T) ∧
      (Y \ A.act S T).card ≤ (Y \ A.act Y T).card + 2*d := by
  have hu := lost_card A Y S T
  have hj := new_card hs h
  have hn := card_sdiff_add_card_inter (Y \ S) I
  have hm := A.act_mono hs T
  have hp := cuts_step f ht hm (d := d) (by omega)
  refine ⟨by omega, ?_⟩
  rw [card_sdiff_of_subset (hm.trans ht), card_sdiff_of_subset ht]
  rw [card_sdiff_of_subset hm] at hu
  omega

theorem Setup.step (q : Setup A B u H d) (f : Fin n → κ)
    (hsmall : 16 * (small (A.fullImage B) f (8*d)).card ≤ A.rank B)
    (ht : A.act (A.fullImage B) T ⊆ A.fullImage B)
    (hmiss : 200 * (A.fullImage B \ A.act (A.fullImage B) T).card ≤ A.rank B) :
    ∃ v : List ι, v.length ≤ n^2 ∧
      let Y := A.fullImage B
      let w := ((u++B)++(v++B))++T
      A.act Y w ⊆ Y ∧
      2 * cuts Y f (A.act Y T) + d ≤ 2 * cuts Y f (A.act Y w) ∧
      (Y \ A.act Y w).card ≤ (Y \ A.act Y T).card + 2*d := by
  let Y := A.fullImage B
  let D := bad Y f (A.act Y T) d
  obtain ⟨I, hI, hi⟩ := remove_bad_origins Y D (fun x => A.evalFrom x T)
  change I.card ≤ 2 * (Y.card - (A.act Y T).card) + D.card at hI
  rw [← card_sdiff_of_subset ht] at hI
  change I.card ≤ 2 * (Y \ A.act Y T).card + D.card at hI
  have he : 10*I.card ≤ A.rank B := by
    have hD : D.card ≤ (small Y f (8*d)).card + 4*(Y \ A.act Y T).card :=
      bad_card f _ _ _
    change 16 * (small Y f (8*d)).card ≤ Y.card at hsmall
    change 200 * (Y \ A.act Y T).card ≤ Y.card at hmiss
    change 10*I.card ≤ Y.card
    omega
  obtain ⟨v,hv,hz,hu,hc⟩ := q.place he
  refine ⟨v,hv,?_⟩
  have hs : A.act Y ((u++B)++(v++B)) ⊆ Y := by
    rw [DFA.act_append]
    exact returns A B v _
  dsimp only
  rw [DFA.act_append]
  exact ⟨(A.act_mono hs T).trans ht, step_gain f hs ht hi hz hu hc⟩

end Cerny.Pulse
