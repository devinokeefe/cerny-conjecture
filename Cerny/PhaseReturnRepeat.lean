module

public import Cerny.PhaseReturnHits

/-!
# S1. Repetition until a prescribed rank is reached
-/

@[expose] public section

namespace DFA

variable {α σ : Type*} [DecidableEq σ] {Y : Finset σ} {d D L C : ℕ}

/-- S1.4. Each advance is allowed to depend on the current subset.
The image always stays inside Y. This bounds the last overshoot by L. -/
theorem repeat_advances (A : DFA α σ) (htarget : 10 * D ≤ Y.card)
    (hadvance : ∀ Z ⊆ Y, 10 * (Y \ Z).card ≤ Y.card →
      ∃ v : List α, v.length ≤ C ∧ A.act Z v ⊆ Y ∧
        d ≤ 2 * (Z.card - (A.act Z v).card) ∧ Z.card - (A.act Z v).card ≤ L)
    (k : ℕ) (Z : Finset σ) (hz : Z ⊆ Y) (hnear : Y.card - Z.card ≤ D + L)
    (hk : 2 * D ≤ 2 * (Y.card - Z.card) + k * d) :
    ∃ h : List α, h.length ≤ k * C ∧ A.act Z h ⊆ Y ∧
      D ≤ Y.card - (A.act Z h).card ∧ Y.card - (A.act Z h).card ≤ D + L := by
  induction k generalizing Z with
  | zero =>
    exact ⟨[], by simp, by simpa only [act_nil] using hz,
      by rw [act_nil]; omega, by simpa only [act_nil] using hnear⟩
  | succ k ih =>
    by_cases hdone : D ≤ Y.card - Z.card
    · exact ⟨[], by simp, by simpa only [act_nil] using hz, by simpa only [act_nil] using hdone,
        by simpa only [act_nil] using hnear⟩
    have hpart := Finset.card_sdiff_add_card_eq_card hz
    obtain ⟨v, hv, hsub, hstep, hsmall⟩ := hadvance Z hz (by omega)
    have hcard := A.card_act_le Z v
    rw [Nat.succ_mul k d] at hk
    obtain ⟨h, hh, hy, hd, hu⟩ := ih _ hsub (by omega) (by omega)
    exact ⟨v ++ h, by rw [List.length_append, Nat.succ_mul]; omega,
      by simpa only [act_append] using hy, by simpa only [act_append] using hd,
      by simpa only [act_append] using hu⟩

/-- S1.5. No more than 2D/d + 1 advances are needed. -/
theorem first_crossing (A : DFA α σ) (hpos : 0 < d) (hd : d ≤ D)
    (htarget : 10 * D ≤ Y.card)
    (hadvance : ∀ Z ⊆ Y, 10 * (Y \ Z).card ≤ Y.card →
      ∃ v : List α, v.length ≤ C ∧ A.act Z v ⊆ Y ∧
        d ≤ 2 * (Z.card - (A.act Z v).card) ∧ Z.card - (A.act Z v).card ≤ L) :
    ∃ h : List α, d * h.length ≤ 3 * D * C ∧ A.act Y h ⊆ Y ∧
      D ≤ Y.card - (A.act Y h).card ∧ Y.card - (A.act Y h).card ≤ D + L := by
  let k := 2 * D / d + 1
  have hmod := Nat.mod_add_div (2 * D) d
  have hrem := Nat.mod_lt (2 * D) hpos
  have hk : 2 * D ≤ k * d := by
    rw [Nat.mul_comm k d]
    unfold k
    rw [Nat.mul_succ]
    omega
  have hkb : d * k ≤ 3 * D := by
    unfold k
    rw [Nat.mul_succ]
    omega
  obtain ⟨h, hh, hsub, hlow, hhigh⟩ :=
    A.repeat_advances htarget hadvance k Y (Finset.Subset.refl _) (by omega) (by omega)
  refine ⟨h, ?_, hsub, hlow, hhigh⟩
  apply (Nat.mul_le_mul_left d hh).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hkb

end DFA
