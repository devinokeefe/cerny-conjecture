module

public import Cerny.ThreePulseInput
public import Cerny.PulseSequence
public import Cerny.MarkerGrowth

/-! # First tree. Interfaces for arbitrary positive-density marker classes -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Finset Filter Pulse Stat
open scoped Classical

universe u

variable {S : Sequence.{u}} {n H d k : ℕ} {ι : Type u}
    {A : DFA ι (Fin n)} {m : Code ι} {X Y Z I : Finset (Fin n)}
    {b v w u q : List ι} {x y : Fin n} {L : Finset (List ι)}

def Code.colour (m : Code ι) (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (L : Finset (List ι)) (x : Fin n) :=
  L.filter fun v => m.mark A Y v x

theorem Code.eq_colour :
    m.colour A Y L x = m.colour A Y L y ↔ ∀ v ∈ L, m.mark A Y v x ↔ m.mark A Y v y := by
  constructor
  · intro h v hv
    simpa only [colour,mem_filter,hv,true_and] using Finset.ext_iff.mp h v
  intro h
  exact filter_congr h

theorem Code.complement (m : Code ι) (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (L : Finset (List ι)) (K : ℕ) :
    Y \ m.large A Y L K = Marker.small Y (m.colour A Y L) K := by
  ext x
  simp only [Finset.mem_sdiff,large,mem_filter,Marker.small,not_and,not_lt]
  apply and_congr_right
  intro hx
  rw [imp_iff_right hx]
  refine iff_of_eq (congrArg (fun Z : Finset (Fin n) => Z.card ≤ K) ?_)
  simp only [Finset.ext_iff,mem_filter]
  exact fun _ => and_congr_right fun _ => eq_colour.symm.trans (eq_comm.trans Finset.ext_iff)

def Progress : Prop :=
  ∀ {n J K B D T : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {b : List ι} {m : Code ι} {L : Finset (List ι)}
    {Q R : Draw ι} {c δ : ℝ},
    1 < n → 0 < J → 0 < c → 0 ≤ δ →
    16*(2*((J:ℝ)+1)*D+δ*n) ≤ c*n →
    b.length ≤ B → (∀ i, (Q.word i).length ≤ B) →
    (∀ j, (R.word j).length ≤ B) →
    (∀ v : List ι, v.length ≤ 2*B →
      A.rank b - (A.act (A.fullImage b) (v++b)).card ≤ D) →
    (∀ w ∈ m.words, A.act (A.fullImage b) w ⊆ A.fullImage b) →
    (∀ v ∈ L, IsReturn b v ∧ v.length ≤ T) →
    (∀ M : Finset (List ι), M.card ≤ (J+1)*L.card →
      (∀ v ∈ M, IsReturn b v ∧ v.length ≤ T+3*J*B) →
      c*n ≤ (m.large A (A.fullImage b) M K).card) →
    ∃ U : Finset (Fin n), (K:ℝ)/8 ≤ U.card ∧
      (∀ x ∈ U, δ ≤ Marker.freq A (A.fullImage b) Q x x) ∧
      ∀ x ∈ U, ∀ y ∈ U, Marker.dist A (m.colour A (A.fullImage b) L) R b x y ≤
        32 * Real.log n / (c*J)

def PulseLists (P : CaseASequence S) (a : ℝ) (K : ℕ) (t s : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ i in atTop,
    let A := S.A i
    let b := (P.q i).B
    let Y := A.fullImage b
    let n := S.n i
    ∃ m : Code (S.Letter i), m.words.card ≤ K ∧
      (∀ w ∈ m.words, A.act Y w ⊆ Y ∧ w.length ≤ powerBudget n a) ∧
      ∀ L : Finset (List (S.Letter i)), L.card ≤ powerBudget n ε →
        (∀ v ∈ L, IsReturn b v ∧ v.length ≤ powerBudget n t) →
        64*(Y \ m.large A Y L (powerBudget n s)).card ≤ A.rank b

end Cerny.Triple
