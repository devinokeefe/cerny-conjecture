module

public import Cerny.FourCut

/-!
# Simultaneous counts (17). The primitive support threshold

Use the first integer cutoff whose supports cover more than half the
chart. The one-point comparison gives a common error for this cutoff
and its predecessor.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Rowan Stat
open scoped Classical

variable {n B d : ℕ} {ι : Type*} {G : Draw ι}
    {A : DFA ι (Fin n)} {X : Finset (Fin n)} {D : List ι} {ρ : ℝ}

structure Threshold (R : Type*) [Field R] (A : DFA ι (Fin n))
    (X : Finset (Fin n)) (D : List ι) (s : ℕ) (E : ℝ) : Prop where
  positive : 0 < s
  bound : s ≤ n
  half : X.card < 2*(carrier (cut (null R A X D) s)).card
  most : ((X \ carrier (cut (null R A X D) s)).card : ℝ) ≤ E
  below : ((carrier (cut (null R A X D) (s-1))).card : ℝ) ≤ E

theorem threshold (R : Type*) [Field R] (g : Route A X G B d ρ)
    (h : X.card < 2*(carrier (null R A X D)).card) :
    ∃ s, Threshold R A X D s (2*(X.card*ρ+4*d)) := by
  let V := null R A X D
  let C := fun t => carrier (cut V t)
  have hs (t : ℕ) : C t ⊆ X := (carrier_mono (cut_le V t)).trans (carrier_null _ _ _ _)
  have hb (t : ℕ) : ((C t).card : ℝ) ≤ 2*(X.card*ρ+4*d) ∨
      ((X \ C t).card : ℝ) ≤ 2*(X.card*ρ+4*d) :=
    g.alternative (hs t) (null_cut_survives _ _ _ _ _)
  have hn : X.card < 2*(C n).card := by simpa [C,V] using h
  have h0 : C 0 = ∅ := carrier_cut_zero _
  have hex : ∃ t, X.card < 2*(C t).card := ⟨n,hn⟩
  let s := Nat.find hex
  have hall : X.card < 2*(C s).card := Nat.find_spec hex
  have hpos : 0 < s := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,h0,card_empty] at hall
    omega
  refine ⟨s,hpos,Nat.find_min' hex hn,hall,?_,?_⟩
  · rcases hb s with hl | hr
    · apply le_trans _ hl
      apply Nat.cast_le.mpr
      change (X \ C s).card ≤ (C s).card
      rw [card_sdiff_of_subset (hs s)]
      omega
    · exact hr
  · have hl : ¬ X.card < 2*(C (s-1)).card :=
      Nat.find_min hex (show s-1 < s by omega)
    rcases hb (s-1) with h₁ | h₂
    · exact h₁
    apply le_trans _ h₂
    apply Nat.cast_le.mpr
    change (C (s-1)).card ≤ (X \ C (s-1)).card
    rw [card_sdiff_of_subset (hs (s-1))]
    omega

theorem rational_threshold (g : Route A X G B d ρ)
    (h : X.card < 2*(possible X (Null A D)).card) :
    ∃ s, Threshold ℚ A X D s (2*(X.card*ρ+4*d)) :=
  threshold ℚ g (by rwa [rational_carrier])

end Cerny.Four
