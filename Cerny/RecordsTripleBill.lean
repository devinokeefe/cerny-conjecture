module

public import Cerny.ThreeMarkerEvent

/-! # Ratio three. Charging tests to disjoint terminal triples. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Stat Finset _root_.Cerny.Triple.Tree
open scoped Classical

universe u

variable {n J K B H T : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y Z U : Finset (Fin n)} {G : Draw ι} {e d M E : ℝ}
    {h D g : List ι} {ρ ρ' : Fin n → ℝ}
    {Ω : Type} [Fintype Ω] {p : FiniteLaw Ω} {C : Ω → Finset (Finset (Fin n))}
    {m : Code ι} {L : Finset (List ι)}


def fee (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (ρ : Fin n → ℝ)
    (w : List ι) (V : Finset (Fin n)) := |(∑ x ∈ A.hits Y w V, ρ x)-1|

def bill (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (ρ ρ' : Fin n → ℝ)
    (m : Code ι) (L : Finset (List ι)) (g : List ι) (V : Finset (Fin n)) :=
  ∑ v ∈ L, (fee A Y ρ' v V +
    ∑ w ∈ m.words, (fee A Y ρ (w++v) V + fee A Y ρ (g++(w++v)) V))

theorem bill_nonneg (V : Finset (Fin n)) : 0 ≤ bill A Y ρ ρ' m L g V := by
  unfold bill fee
  exact sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (sum_nonneg
    fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem bill_pass {V : Finset (Fin n)}
    (hb : bill A Y ρ ρ' m L g V < 1/100) (v) (hv : v ∈ L) :
    fits ρ' (A.hits Y v V) ∧ ∀ w ∈ m.words,
      fits ρ (A.hits Y (w++v) V) ∧ fits ρ (A.hits Y (g++(w++v)) V) := by
  unfold bill fee at hb
  have ht := le_trans (single_le_sum (fun _ _ => add_nonneg
    (abs_nonneg _) (sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))) hv) hb.le
  refine ⟨le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    add_nonneg (abs_nonneg _) (abs_nonneg _))) ht,?_⟩
  intro w hw
  have hh := le_trans (le_add_of_nonneg_left (abs_nonneg _)) ht
  have ha := le_trans (single_le_sum
    (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hw) hh
  exact ⟨le_trans (le_add_of_nonneg_right (abs_nonneg _)) ha,
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) ha⟩

theorem bill_bound (a : Data A Y G ρ ρ' Z U h B K e d)
    (t : Terminal A Y D ρ ρ' p C H M E e) (c : Certified A Y U ρ ρ' B J m)
    (hroom : (J+J+2)*B + T ≤ H) (hL : ∀ v ∈ L, A.act Y v ⊆ Y ∧ v.length ≤ T)
    (i : Ω) (j : G.Ω) :
    ∑ V ∈ C i, bill A Y ρ ρ' m L (G.word j) V ≤
      (1+2*(m.words.card:ℝ))*L.card*E := by
  unfold bill
  rw [sum_comm]
  calc
    _ ≤ ∑ _v ∈ L, (E + ∑ _w ∈ m.words, (E+E)) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨hret,hlen⟩ := hL v hv
      rw [sum_add_distrib,sum_comm (s:=C i) (t:=m.words)]
      refine add_le_add (t.test' i v (hlen.trans (by omega)) hret) (sum_le_sum ?_)
      intro w hw
      have hr : A.act Y (w++v) ⊆ Y := by
        rw [A.act_append]
        exact (A.act_mono (c.inside w hw) v).trans hret
      have hr' : A.act Y (G.word j ++ (w++v)) ⊆ Y := by
        rw [A.act_append]
        exact (A.act_mono (a.returns j) _).trans hr
      have hlen' := c.length w hw
      have hlen'' := a.room j
      rw [Nat.succ_mul] at hroom
      rw [sum_add_distrib]
      exact add_le_add (t.test i _ (by rw [List.length_append]; omega) hr)
        (t.test i _ (by rw [List.length_append,List.length_append]; omega) hr')
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

end Cerny.Triple

