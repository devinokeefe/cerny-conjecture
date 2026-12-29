module

public import Cerny.PulseSequencePick

/-!
# Marker amplification (8), (10). Iterating the greedy choice

The membership list grows by at most its original length per step.
There is a separate section of surviving sites at each step, missing
at most twice the total of the one-step rank losses.
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse.Sequential

open Stat Finset Real
open scoped Classical

variable {ι : Type*} {n J K B D T : ℕ} {A : DFA ι (Fin n)}
    {X H : Finset (Fin n)} {L : Finset (List ι)}
    {b q : List ι} {R : Draw ι} {r E δ : ℝ}

theorem costs {s y z h j : ℕ} (hj : j ≤ J) (hs : (s:ℝ) ≤ E) (hz : z ≤ 2*j*D)
    (hh : (h:ℝ) ≤ 2*D+δ*n)
    (he : 16*(E+2*((J:ℝ)+1)*D+δ*n) ≤ y) :
    16*(s+z+h) ≤ y := by
  have hz' : (z:ℝ) ≤ 2*J*D := by
    exact_mod_cast (hz.trans (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hj)))
  exact_mod_cast (show (16:ℝ)*(s+z+h) ≤ y by linarith only [hs,hz',hh,he])

theorem repeat_steps
    (hX : X ⊆ A.fullImage b) (hr : 0 ≤ r)
    (hq : q.length ≤ B) (hw : ∀ i, (R.word i).length ≤ B) (hb : b.length ≤ B)
    (hd : ∀ v : List ι, v.length ≤ 2*B →
      A.rank b - (A.act (A.fullImage b) (v++b)).card ≤ D)
    (hL : ∀ v ∈ L, IsReturn b v ∧ v.length ≤ T)
    (hsmall : ∀ M : Finset (List ι), M.card ≤ (J+1)*L.card →
      (∀ v ∈ M, IsReturn b v ∧ v.length ≤ T+3*J*B) →
      ((sites A b X M K).card:ℝ) ≤ E)
    (hH : ((A.fullImage b \ H).card:ℝ) ≤ 2*D+δ*n)
    (he : 16*(E+2*((J:ℝ)+1)*D+δ*n) ≤ A.rank b)
    (hnear : ∀ x, 8*(near (A.fullImage b) H (separation A X L R b q) r x).card < K)
    (j : ℕ) (hj : j ≤ J) :
    ∃ M : Finset (List ι), M.card ≤ (j+1)*L.card ∧
      (∀ v ∈ M, IsReturn b v ∧ v.length ≤ T+3*j*B) ∧
    ∃ Z ⊆ A.fullImage b, (A.fullImage b \ Z).card ≤ 2*j*D ∧
      volume Z (pattern A X M) + j*((A.rank b:ℝ)*r/4) ≤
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
    have hB := hsmall M (hC.trans
      (Nat.mul_le_mul_right L.card (Nat.add_le_add_right hj' 1))) (by
        intro v hv
        exact ⟨(hM v hv).1,(hM v hv).2.trans (by gcongr)⟩)
    have hnear' (x) : 8*(near Z H (separation A X L R b q) r x).card < K := by
      apply lt_of_le_of_lt _ (hnear x)
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro y hy
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
      obtain ⟨h₃,h₄⟩ := mem_inter.mp h₁
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hz h₃,h₄⟩,h₂⟩
    obtain ⟨w,hwb,Z',hh,hh',hn⟩ := advance hX hz hr hq hw hd
      (fun v hv => (hM v hv).1) (costs hj' hB hz' hH he) hnear'
    refine ⟨_,shift_size hC _,shift_room hL hM hwb hb,_,hh,?_,?_⟩
    · rw [mul_add,add_mul]
      exact hh'.trans (Nat.add_le_add hz' (by simp))
    · rw [Nat.cast_succ]
      linarith only [hv,hn]

end Cerny.Pulse.Sequential
