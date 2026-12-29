module

public import Cerny.PhaseFair

/-!
# B.4. Threshold selection and a fresh deterministic branch
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset

variable {Q : Type*} {j : ℕ} {τ : ℝ}

/-- B.4.31. The j equally spaced thresholds have disjoint forbidden
neighborhoods, and there are fewer than j marked labels. -/
theorem choose_threshold (D : Finset Q) (α : Q → ℝ) (hj : D.card < j)
    (hτ : τ = 1 / (12 * j)) :
    ∃ q : ℝ, 1/3 ≤ q ∧ q ≤ 2/3 ∧ ∀ x ∈ D, τ ≤ |α x - q| := by
  have hp : 0 < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  let q (i : Fin j) : ℝ := 1/3 + (i.val : ℝ) / (3 * j)
  have hq (i : Fin j) : 1/3 ≤ q i ∧ q i ≤ 2/3 := by
    have hi : (i.val : ℝ) < (j : ℝ) := by exact_mod_cast i.isLt
    unfold q
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have hh : (i.val : ℝ) / (3 * j) ≤ 1/3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
  have hsep (i l : Fin j) (hil : i.val < l.val) : q i + 2 * τ ≤ q l := by
    have hi : (i.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast hil
    unfold q
    rw [hτ]
    field_simp
    linarith
  by_contra! hn
  have hh (i : Fin j) : ∃ x : D, |α x - q i| < τ := by
    obtain ⟨x, hx, hx'⟩ := hn (q i) (hq i).1 (hq i).2
    exact ⟨⟨x,hx⟩, hx'⟩
  choose f hf using hh
  have hneq (i l : Fin j) (hil : i.val < l.val) : f i ≠ f l := by
    intro he
    have hi := abs_lt.mp (hf i)
    rw [he] at hi
    linarith [hi.2, (abs_lt.mp (hf l)).1, hsep i l hil]
  have hinj : Function.Injective f := by
    intro i l he
    rcases lt_trichotomy i.val l.val with h | h | h
    · exact (hneq i l h he).elim
    · exact Fin.ext h
    · exact (hneq l i h he.symm).elim
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

private lemma ordered_fresh {q x y : ℝ} {U V : Prop} (hτ : τ ≤ 1/3) (h₀ : 0 ≤ τ)
    (hlo : 1/3 ≤ q) (hhi : q ≤ 2/3)
    (hu : U → q + τ ≤ x) (hv : V → y + τ ≤ q) (h : x - y < τ) :
    (¬ U ∧ 1/3 ≤ |1 - x|) ∨ (¬ V ∧ 1/3 ≤ |0 - y|) := by
  by_contra! hn
  obtain ⟨h₁, h₂⟩ := hn
  by_cases hU : U <;> by_cases hV : V
  · linarith [hu hU, hv hV]
  · linarith [hu hU, (abs_lt.mp (h₂ hV)).1]
  · linarith [hv hV, (abs_lt.mp (h₁ hU)).2]
  · linarith [(abs_lt.mp (h₁ hU)).2, (abs_lt.mp (h₂ hV)).1]

/-- B.4.32. If the two branch means do not give a gap, at least one
fresh branch differs from its anchor bit by a third in expectation. -/
theorem fresh_choice {q : ℝ} (old a : Bool → Prop) (β : Bool → ℝ)
    (hτ : τ ≤ 1/3) (hlo : 1/3 ≤ q) (hhi : q ≤ 2/3)
    (ha : ¬ (a false ↔ a true))
    (hu : ∀ b, old b → a b → q + τ ≤ β b)
    (hv : ∀ b, old b → ¬ a b → β b + τ ≤ q)
    (h : |β true - β false| < τ) :
    ∃ b, ¬ old b ∧ 1/3 ≤ |flag (a b) - β b| := by
  have go (b c : Bool) (hb : a b) (hc : ¬ a c) (hbc : β b - β c < τ) :
      ∃ e, ¬ old e ∧ 1/3 ≤ |flag (a e) - β e| := by
    rcases ordered_fresh hτ ((abs_nonneg _).trans h.le) hlo hhi (fun u => hu b u hb)
      (fun v => hv c v hc) hbc with h₁ | h₂
    · exact ⟨b, h₁.1, by rw [flag_of_true hb]; exact h₁.2⟩
    · exact ⟨c, h₂.1, by rw [flag_of_false hc]; exact h₂.2⟩
  by_cases hb : a true
  · exact go true false hb (fun hc => ha ⟨fun _ => hb, fun _ => hc⟩) (abs_lt.mp h).2
  · have hc : a false := by
      by_contra hn
      exact ha (iff_of_false hn hb)
    exact go false true hc hb (by linarith [(abs_lt.mp h).1])

end Cerny.Phase.Game
