module

public import Cerny.RowanLimits

/-!
# Rowan (4) and (5). Uniform bounds from the relative size of exceptions
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan.Limits

variable {n L : ℕ} {α R r ρ D E τ B : ℝ} {Y : Finset (Fin n)}
    (q : Limits n L α R r)

include q

theorem drift (hρ : 0 ≤ ρ) (h : ρ * (n:ℝ)^4 ≤ 1) :
    ((n^2 : ℕ) : ℝ) * (Y.card * ρ) ≤ 1/r := by
  rw [Nat.cast_pow, le_div_iff₀ q.pos]
  have hr := q.pos
  have hY : (Y.card : ℝ) ≤ n := by exact_mod_cast (Y.card_le_univ.trans_eq (Fintype.card_fin n))
  calc
    _ ≤ (n : ℝ)^2 * (n*ρ) * n := by gcongr; exact q.states
    _ = ρ * (n:ℝ)^4 := by ring
    _ ≤ _ := h

theorem small_mix (hρ : 0 ≤ ρ) (h : ρ * (n:ℝ)^4 ≤ 1) :
    ρ * (n:ℝ) ≤ 1 ∧ ρ ≤ 1/16 := by
  have hn : 10 ≤ (n:ℝ) := q.large.trans q.states
  have hu : (n:ℝ)^2 ≤ (n:ℝ)^4 := pow_le_pow_right₀ q.nonempty (by decide)
  constructor
  · exact (mul_le_mul_of_nonneg_left
      (show (n:ℝ) ≤ (n:ℝ)^4 by nlinarith only [hn, hu]) hρ).trans h
  · linarith only [h, mul_le_mul_of_nonneg_left
      (show (16:ℝ) ≤ (n:ℝ)^4 by nlinarith only [hn, hu]) hρ]

theorem rare (hY : Y.Nonempty) (hρ : 0 ≤ ρ) (h : ρ * (n:ℝ)^4 ≤ 1)
    (ht : τ ≤ 1/16) (hE : E ≤ τ*Y.card) :
    E/Y.card + ρ ≤ 1/8 := by
  have hpos : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY)
  have hl := (div_le_iff₀ hpos).mpr hE
  linarith only [hl, ht, (q.small_mix hρ h).2]

theorem motion (hY : Y.Nonempty) (hρ : 0 ≤ ρ) (h : ρ * (n:ℝ)^4 ≤ 1)
    (ht : 0 ≤ τ) (hD : D ≤ τ*Y.card) (hB : 0 ≤ B) :
    D*(B / Y.card + ρ) ≤ τ * (B+1) := by
  have hpos : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hY)
  have hy : (Y.card : ℝ) ≤ n := by exact_mod_cast (Y.card_le_univ.trans_eq (Fintype.card_fin n))
  have hl := (mul_le_mul_of_nonneg_left hy hρ).trans (q.small_mix hρ h).1
  calc
    _ ≤ τ * Y.card * (B / Y.card + ρ) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = τ * (B + ρ * Y.card) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) ht

end Cerny.Rowan.Limits
