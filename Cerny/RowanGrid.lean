module

public import Cerny.RowanCode
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Rowan (7). Sending the clipped coordinates on the capped event

An (n+1)-point grid in each coordinate suffices for relative error at
most 1/n times the clipping height. Only the probability of the cap is
charged for this part of the record.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Finset Real

variable {n : ℕ} {B u : ℝ} {Ω : Type} [Fintype Ω]

def encode (n : ℕ) (B x : ℝ) : Fin (n+1) :=
  ⟨min n ⌊x * n / B⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

def decode (B : ℝ) (i : Fin (n+1)) := B * i.val / n

theorem decode_mem (hn : 0 < (n : ℝ)) (hB : 0 ≤ B) (i : Fin (n+1)) :
    0 ≤ decode B i ∧ decode B i ≤ B := by
  unfold decode
  exact ⟨by positivity, (div_le_iff₀ hn).mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hB)⟩

theorem decode_error (hn : 0 < (n : ℝ)) (hB : 0 < B) (hu : 1 / (n : ℝ) ≤ u)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ B) :
    |decode B (encode n B x) - x| ≤ B * u := by
  have hq : x * n / B ≤ (n : ℝ) := by
    rw [div_le_iff₀ hB, mul_comm _ B]
    exact mul_le_mul_of_nonneg_right hx' hn.le
  have hl := Nat.floor_le (by positivity : 0 ≤ x * n / B)
  have hle : ⌊x * n / B⌋₊ ≤ n := Nat.cast_le.mp (hl.trans hq)
  have h₁ := (le_div_iff₀ hB).mp hl
  have h₂ := (div_lt_iff₀ hB).mp (Nat.lt_floor_add_one (x * n / B))
  simp only [decode, encode, min_eq_right hle]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu hB.le)
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hn).mpr (by linarith only [h₁]))),
    neg_sub, mul_one_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
  linarith only [h₂]

theorem grid_card (n : ℕ) :
    log (Fintype.card (Fin n → Fin (n+1))) = n * log (n + 1 : ℝ) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  simp

/-- Form a record for the original prior by adding optional full rows to
a regular record which is accurate only off the cap. -/
theorem record_grid (d : FiniteLaw Ω) (P : Ω → Fin n → ℝ) (Y H : Finset (Fin n))
    (hn : 0 < (n : ℝ)) (hB : 0 < B) (hu : 1 / (n : ℝ) ≤ u)
    (hp : ∀ i x, 0 ≤ P i x) (Cap : Ω → Prop)
    {T : Type} [Fintype T] {L : ℝ} (A : Ω → T) (f : T → Fin n → ℝ)
    (hA : (d.transport A).entropy ≤ L) (hf : ∀ t y, 0 ≤ f t y ∧ f t y ≤ B)
    (h : ∀ i, ¬Cap i → ∀ y ∈ Y, y ∉ H → |f (A i) y - min (P i y) B| ≤ B * u) :
    Recorded d P Y H B u (L + (log 2 + d.prob Cap * (n * log (n+1 : ℝ)))) := by
  classical
  let Z := fun i y => encode n B (min (P i y) B)
  let R := T × Option (Fin n → Fin (n+1))
  let a : Ω → R := fun i => (A i, if Cap i then some (Z i) else none)
  let g : R → Fin n → ℝ := fun t y =>
    match t.2 with
    | none => f t.1 y
    | some z => decode B (z y)
  refine ⟨R, inferInstance, a, g, ?_, ?_, ?_⟩
  · have hc := extra_cost d A Z Cap
    rw [grid_card] at hc
    exact hc.trans (add_le_add hA le_rfl)
  · rintro ⟨i, _ | z⟩ y
    · exact hf i y
    · exact decode_mem hn hB.le _
  · intro i y hy hy'
    by_cases hc : Cap i
    · simp only [g, a, ite_eq_left hc, Z]
      exact decode_error hn hB hu (le_min (hp i y) hB.le) (min_le_right _ _)
    · simp only [g, a, ite_eq_right hc]
      exact h i hc y hy hy'

end Cerny.Rowan
