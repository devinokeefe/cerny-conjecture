module

public import Cerny.PhaseRowanReadout

/-!
# Rowan. Rounding an unmarked row and testing an integer reading
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Finset

variable {n k : ℕ} {P : Fin n → ℝ} {u b : ℝ} {Z : Fin n → ℕ}

/-- The integer answer has controlled relative error at all ordinary
coordinates. Oversized coordinates are set at the common cap. -/
structure Rounded (P : Fin n → ℝ) (k : ℕ) (u : ℝ) (Z : Fin n → ℕ) : Prop where
  nonneg : ∀ x, 0 ≤ P x
  small : ∀ x, P x ≤ 2 * (k : ℝ) → |P x - Z x| ≤ u * P x
  large : ∀ x, 2 * (k : ℝ) < P x → (Z x : ℝ) = 2 * k

/-- R3.1. An unmarked row admits one deterministic bounded rounding. -/
theorem exists_rounded {Y : Finset (Fin n)}
    (hp : ∀ x, 0 ≤ P x) (hy : ∀ x ∉ Y, P x = 0)
    (hmark : ∀ x ∈ Y, ¬ Mark (2 * k) u P x) :
    ∃ Z, Rounded P k u Z := by
  have hz (x : Fin n) : ∃ m : ℕ,
      (P x ≤ 2 * (k : ℝ) → |P x - m| ≤ u * P x) ∧
      (2 * (k : ℝ) < P x → (m : ℝ) = 2 * k) := by
    by_cases h : P x ≤ 2 * (k : ℝ)
    · rcases (hp x).eq_or_lt with h₀ | h₀
      · exact ⟨0, by simp [← h₀], fun ht => False.elim (not_lt_of_ge h ht)⟩
      have hx : x ∈ Y := by
        by_contra h'
        exact h₀.ne' (hy x h')
      have he : ¬ ∀ m : ℕ, u * P x ≤ |P x - m| :=
        fun he => hmark x hx ⟨h₀, h, he⟩
      push Not at he
      obtain ⟨m, hm⟩ := he
      exact ⟨m, fun _ => hm.le, fun ht => False.elim (not_lt_of_ge h ht)⟩
    · exact ⟨2*k, fun h' => False.elim (h h'), fun _ => by norm_cast⟩
  choose Z hZ using hz
  exact ⟨Z, hp, fun x => (hZ x).1, fun x => (hZ x).2⟩

/-- Real row associated to a nonnegative integer answer. -/
def castRow (Z : Fin n → ℕ) (x : Fin n) : ℝ := Z x

namespace Rounded

variable (h : Rounded P k u Z)
include h

theorem upper (hu : u ≤ 1) (x : Fin n) : castRow Z x ≤ 2 * P x := by
  rcases le_or_gt (P x) (2 * (k : ℝ)) with h₀ | h₀
  · have he := (abs_le.mp (h.small x h₀)).1
    unfold castRow
    linarith only [he, mul_le_mul_of_nonneg_right hu (h.nonneg x)]
  unfold castRow
  linarith only [h.large x h₀, h₀, h.nonneg x]

theorem zero (x : Fin n) (hx : P x = 0) : castRow Z x = 0 := by
  have he := h.small x (hx.trans_le (by positivity))
  unfold castRow
  rw [hx, mul_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at he
  exact le_antisymm he (Nat.cast_nonneg _)

theorem cap (hu : 0 ≤ u) (x : Fin n) :
    |min (castRow Z x) (2 * k) - min (P x) (2 * k)| ≤ 2 * k * u := by
  rcases le_or_gt (P x) (2 * (k : ℝ)) with h₀ | h₀
  · rw [min_eq_left h₀]
    have ht := (h.small x h₀).trans (mul_le_mul_of_nonneg_left h₀ hu)
    rw [mul_comm] at ht
    rw [abs_sub_comm]
    unfold castRow
    rcases le_total (Z x : ℝ) (2 * (k : ℝ)) with hz | hz
    · rw [min_eq_left hz]
      exact ht
    rw [min_eq_right hz, abs_of_nonpos (sub_nonpos.mpr h₀)]
    linarith only [(abs_le.mp ht).1, hz]
  unfold castRow
  rw [h.large x h₀, min_self, min_eq_right h₀.le, sub_self, abs_zero]
  positivity

end Rounded

/-- R3.2. A near reading of the original row fixes its rounded
integer reading exactly. -/
theorem exact_reading {x : ℝ} {m : ℕ} (hk : 1 ≤ k) (hb : |b - k| ≤ 1/10)
    (hu : 0 ≤ u) (hs : 100 * (k : ℝ) * u ≤ 1)
    (hx : |x / b - 1| < 1 / (4 * k)) (hm : |x - m| ≤ u * x) : m = k := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  have hb' : 0 < b := by linarith
  rw [div_sub_one hb'.ne', abs_div, abs_of_pos hb', div_lt_div_iff₀ hb' (by positivity)] at hx
  have ha : |x - b| < 1 / 3 := by
    by_contra! h
    linarith only [hx, hr, hk', mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨ha₁, ha₂⟩ := abs_lt.mp ha
  have hw := hm.trans (mul_le_mul_of_nonneg_left
    (show x ≤ 2 * (k : ℝ) by linarith) hu)
  have h₁ : (k : ℝ) < m + 1 := by linarith [abs_le.mp hw]
  have h₂ : (m : ℝ) < k + 1 := by linarith [abs_le.mp hw]
  exact Nat.le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h₂))
    (Nat.le_of_lt_succ (by exact_mod_cast h₁))

end Cerny.Rowan
