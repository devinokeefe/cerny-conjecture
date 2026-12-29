module

public import Cerny.LocalInput
public import Cerny.Selector

/-!
# Part 9. Short comparisons from the local price window

Appending and prepending a single short word supplies the selector
hypotheses. Appending a word of length at most |w| plus three such
budgets supplies both the terminal history and list tests.
-/

@[expose] public section

noncomputable section

namespace DFA.LocalInput

variable {n L : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {α β η P U : ℝ} {w : List ι} (h : A.LocalInput α β η P U w)

include h

theorem nonneg_price : 0 ≤ P / (n : ℝ) ^ 2 :=
  div_nonneg (zero_le_one.trans h.one_le) (sq_nonneg _)

theorem short (hL : P / (n : ℝ) ^ 2 * L < 1)
    (v : List ι) (hv : v.length ≤ L) :
    (A.rank w : ℝ) - A.rank (w ++ v) ≤ P / (n : ℝ) ^ 2 * v.length ∧
    (A.rank w : ℝ) - A.rank (v ++ w) ≤ P / (n : ℝ) ^ 2 * v.length := by
  have hcost := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) h.nonneg_price).trans hL.le
  exact ⟨h.loss v (hcost.trans (by
    linarith only [h.nonneg,
      mul_nonneg h.nonneg_price (Nat.cast_nonneg w.length : 0 ≤ (w.length : ℝ))])),
    h.prepend v hcost⟩

theorem protected_image (hL : P / (n : ℝ) ^ 2 * L < 1) :
    A.Protected (A.fullImage w) L := by
  have hsmall := A.no_loss_of_loss_lt_one h.nonneg_price hL (h.short hL)
  exact A.protected_of_no_loss (fun v hv => (hsmall v hv).1)

theorem loss_at (hL : P / (n : ℝ) ^ 2 * L < 1)
    (v : List ι) (hv : v.length ≤ w.length + 3 * L) :
    (A.rank w : ℝ) - A.rank (w ++ v) ≤ P / (n : ℝ) ^ 2 * v.length := by
  apply h.loss
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) h.nonneg_price).trans
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hL, h.nonneg]

theorem initial_budget : 2 + P / (n : ℝ) ^ 2 * w.length ≤ (n : ℝ) ^ η :=
  (add_le_add le_rfl (le_add_of_nonneg_left h.nonneg)).trans h.budget

end DFA.LocalInput
