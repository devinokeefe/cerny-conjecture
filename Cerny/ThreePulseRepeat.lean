module

public import Cerny.ThreePulseShift
public import Cerny.ThreePulseWide

/-!
# First tree. Iterating independent choices of new suffixes

Only the mass parameter changes from the sequential argument for
support masks. A lower bound c*n replaces the full chart size.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Filter Pulse Stat Finset
open scoped Classical

universe u

variable {S : Sequence.{u}} {n H d k : ℕ} {ι : Type u}
    {A : DFA ι (Fin n)} {m : Code ι} {X Y Z I : Finset (Fin n)}
    {b v w u q : List ι} {x y : Fin n} {L : Finset (List ι)}

open Pulse.Sequential Real

variable {D T B J K : ℕ} {R Q : Draw ι} {M : Finset (List ι)} {F : Finset (Fin n)}
    {c δ r : ℝ}

theorem repeated_choice
    (hm : ∀ t ∈ m.words, A.act (A.fullImage b) t ⊆ A.fullImage b)
    (hr : 0 ≤ r) (hq : q.length ≤ B) (hR : ∀ j, (R.word j).length ≤ B)
    (hb : b.length ≤ B)
    (hd : ∀ v : List ι, v.length ≤ 2*B →
      A.rank b - (A.act (A.fullImage b) (v++b)).card ≤ D)
    (hL : ∀ v ∈ L, IsReturn b v ∧ v.length ≤ T)
    (hs : ∀ M : Finset (List ι), M.card ≤ (J+1)*L.card →
      (∀ v ∈ M, IsReturn b v ∧ v.length ≤ T+3*J*B) →
      c*n ≤ (m.large A (A.fullImage b) M K).card)
    (hF : ((A.fullImage b \ F).card:ℝ) ≤ 2*D+δ*n)
    (he : 16*(2*((J:ℝ)+1)*D+δ*n) ≤ c*n)
    (hnear : ∀ x, 8*(near (A.fullImage b) F
      (distance m A (A.fullImage b) L R b q) r x).card < K)
    (j : ℕ) (hj : j ≤ J) :
    let Y := A.fullImage b
    ∃ M : Finset (List ι), M.card ≤ (j+1)*L.card ∧
      (∀ v ∈ M, IsReturn b v ∧ v.length ≤ T+3*j*B) ∧
    ∃ Z ⊆ Y, (Y \ Z).card ≤ 2*j*D ∧
      volume Z (m.colour A Y M) + j*(c*n*r/4) ≤
        A.rank b * log (A.rank b) := by
  induction j with
  | zero =>
    refine ⟨L,by simp,?_,A.fullImage b,Subset.rfl,by simp,?_⟩
    · simpa using hL
    · rw [Nat.cast_zero,zero_mul,add_zero]
      exact volume_upper _ _
  | succ j ih =>
    have hj' : j ≤ J := by omega
    obtain ⟨M,hC,hM,Z,hz,hz',hv⟩ := ih hj'
    have hlarge := hs M (hC.trans
      (Nat.mul_le_mul_right L.card (Nat.add_le_add_right hj' 1))) (by
        intro v hv
        exact ⟨(hM v hv).1,(hM v hv).2.trans (by gcongr)⟩)
    have hnear' (x) : 8*(near Z F (distance m A (A.fullImage b) L R b q) r x).card < K := by
      apply lt_of_le_of_lt _ (hnear x)
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro y hy
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
      obtain ⟨h₃,h₄⟩ := mem_inter.mp h₁
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hz h₃,h₄⟩,h₂⟩
    have hc : 16*(((A.fullImage b \ Z).card:ℝ)+(A.fullImage b \ F).card) ≤ c*n := by
      have hle : ((A.fullImage b \ Z).card:ℝ) ≤ 2*J*D := by
        exact_mod_cast (hz'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hj')))
      linarith only [hle,hF,he]
    obtain ⟨i,hg⟩ := choose_pulse hz hr hlarge hc hnear'
    have hw : (q ++ R.word i).length ≤ 2*B := by
      rw [List.length_append,two_mul]
      exact Nat.add_le_add hq (hR i)
    obtain ⟨Z',hh,hh',hn⟩ := shift_volume L hm (fun v hv => (hM v hv).1) hz
      (returns _ b _ _) (hd _ hw)
    refine ⟨_,shift_size hC _,shift_room hL hM hw hb,_,hh,?_,?_⟩
    · rw [mul_add,add_mul]
      exact hh'.trans (Nat.add_le_add hz' (by simp))
    · rw [Nat.cast_succ]
      linarith only [hv,hn,hg]

end Cerny.Triple
