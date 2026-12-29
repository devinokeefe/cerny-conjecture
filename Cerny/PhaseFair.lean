module

public import Cerny.PhaseCondition
public import Cerny.RecordsLaw

/-!
# B.4. Advantage at an independent binary cut
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset

def fair (k : ℕ) : FiniteLaw (Bits k) :=
  FiniteLaw.uniformOn univ univ_nonempty

variable {k : ℕ}

lemma fair_prob (P : Bits k → Prop) :
    (Fintype.card (Bits k) : ℝ) * (fair k).prob P = ∑ b, flag (P b) := by
  have hn : 0 < (Fintype.card (Bits k) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [FiniteLaw.prob, fair, FiniteLaw.mean_uniformOn, card_univ,
    ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

lemma bitValue_flag {b : Bool} {P : Prop} (h : b = true ↔ P) : bitValue b = flag P := by
  rw [← h]
  cases b <;> simp [bitValue]

def GoodBit (i : Fin k) (Y : Bits k → Bool) (τ : ℝ) : Prop :=
  (Fintype.card (Bits k) : ℝ) * (τ / 2) ≤ |∑ b, signBit i b * bitValue (Y b)|

/-- B.4.28. Pair each bit string with its flip at i, using that both
branch tests are fixed by strictly earlier choices. -/
theorem goodBit_of_gap {i : Fin k} {Y : Bits k → Bool} {τ : ℝ}
    (X : Bool → Bits k → Prop)
    (h : ∀ c b, X c (flipBit i b) = X c b)
    (hy : ∀ b, Y b = true ↔ X (b i) b)
    (hgap : τ ≤ |(fair k).prob (X true) - (fair k).prob (X false)|) :
    GoodBit i Y τ := by
  let g (b : Bits k) := signBit i b * bitValue (Y b)
  have hh (b : Bits k) :
      g b + g (flipBit i b) = flag (X true b) - flag (X false b) := by
    dsimp only [g]
    rw [bitValue_flag (hy b), bitValue_flag (hy _), h, signBit_flip]
    cases hb : b i <;> simp [signBit, hb] <;> ring
  have hs : 2 * ∑ b, g b = Fintype.card (Bits k) *
      ((fair k).prob (X true) - (fair k).prob (X false)) := by
    have ht := sum_congr (s₁ := univ) rfl (fun b _ => hh b)
    rw [sum_add_distrib, Equiv.sum_comp (flipBit i) g, sum_sub_distrib] at ht
    rw [mul_sub, fair_prob, fair_prob, two_mul]
    exact ht
  have he := congrArg abs hs
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Bits k)))] at he
  change _ ≤ |∑ b, g b|
  linarith [mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) (Fintype.card (Bits k)))]

end Cerny.Phase.Game
