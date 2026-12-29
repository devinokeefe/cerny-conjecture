module

public import Cerny.PhaseBits
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# B.4. A product code for integer records

Each record has n entries in {0,...,n}. Shorter records can be padded by ones.
Every entry away from 1 pays one unit of squared loss or more.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset Real

variable {n k : ℕ}

abbrev Record (n : ℕ) := Fin n → Fin (n + 1)

def digitWeight (a : Fin (n + 1)) : ℝ :=
  ((n : ℝ) / (n + 1)) * (if a.val = 1 then 1 else 0) + 1 / (n + 1 : ℝ) ^ 2

def recordWeight (z : Record n) : ℝ := ∏ i, digitWeight (z i)

def recordLoss (z : Record n) : ℝ := ∑ i, ((z i).val - 1 : ℝ) ^ 2

lemma digitWeight_pos (a : Fin (n + 1)) : 0 < digitWeight a := by
  unfold digitWeight
  split <;> positivity

lemma recordWeight_pos (z : Record n) : 0 < recordWeight z :=
  prod_pos fun i _ => digitWeight_pos (z i)

lemma digitWeight_sum (hn : 0 < n) : ∑ a : Fin (n + 1), digitWeight a = 1 := by
  let a₁ : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩
  have hsum : ∑ a : Fin (n + 1), (if a.val = 1 then (1 : ℝ) else 0) = 1 := by
    have h (a : Fin (n + 1)) : a.val = 1 ↔ a = a₁ := by
      change a.val = a₁.val ↔ a = a₁
      exact Fin.ext_iff.symm
    simp [h]
  unfold digitWeight
  rw [sum_add_distrib, ← mul_sum, hsum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  field_simp

/-- B.4.6. The code weights are normalized on the entire product space. -/
theorem recordWeight_sum (hn : 0 < n) : ∑ z : Record n, recordWeight z = 1 := by
  unfold recordWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Fin (n + 1)) => digitWeight a)]
  simp [digitWeight_sum hn]

lemma digitLoss_ge_one (a : Fin (n + 1)) (ha : a.val ≠ 1) :
    1 ≤ (a.val - 1 : ℝ) ^ 2 := by
  have h : a.val = 0 ∨ 2 ≤ a.val := by omega
  rcases h with h | h
  · norm_num [h]
  · have h' : (2 : ℝ) ≤ a.val := by exact_mod_cast h
    nlinarith

lemma digitWeight_cost (hn : 0 < n) (a : Fin (n + 1)) :
    -log (digitWeight a) ≤ 1 / (n : ℝ) + 2 * log (n + 1) * (a.val - 1 : ℝ) ^ 2 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 0 < (n : ℝ) + 1 := by positivity
  by_cases ha : a.val = 1
  · have h : (n : ℝ) / (n + 1) ≤ digitWeight a := by
      simp only [digitWeight, ha, ite_true, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    have hlog := log_le_log (div_pos hn' hn₁) h
    have hi := log_le_sub_one_of_pos (div_pos hn₁ hn')
    rw [log_div hn₁.ne' hn'.ne'] at hi
    rw [log_div hn'.ne' hn₁.ne'] at hlog
    rw [ha, Nat.cast_one, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    have hratio : ((n : ℝ) + 1) / n - 1 = 1 / (n : ℝ) := by field_simp; ring
    linarith
  · have hlog : 0 ≤ log (n + 1 : ℝ) := log_nonneg (by linarith)
    have h := mul_le_mul_of_nonneg_left (digitLoss_ge_one a ha)
      (show 0 ≤ 2 * log (n + 1 : ℝ) by positivity)
    simp only [digitWeight, ite_eq_right ha, mul_zero, zero_add, one_div, log_inv, neg_neg,
      log_pow, Nat.cast_ofNat]
    linarith [inv_pos.mpr hn']

/-- B.4.7. The logarithmic code cost is controlled by the total squared loss.
The log factor uses only the state count. -/
theorem recordWeight_cost (hn : 0 < n) (z : Record n) :
    -log (recordWeight z) ≤ 1 + 2 * log (n + 1) * recordLoss z := by
  have h : ∑ _ : Fin n, 1 / (n : ℝ) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    field_simp
  unfold recordWeight recordLoss
  rw [log_prod (fun i _ => (digitWeight_pos (z i)).ne'), ← sum_neg_distrib, mul_sum]
  conv_rhs => lhs; rw [← h]
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => digitWeight_cost hn (z i)

/-- B.4.8. Lower bound on expected squared loss at any public datum admitting
exact suffix decoding of all k cuts. -/
theorem decoder_loss_lower (hn : 0 < n) (encode : Bits k → Record n)
    {D : Fin k → Record n → Bits k → ℝ} (hsuf : SuffixDecoder D)
    (hD : ∀ i z b, |D i z b| ≤ 1) {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hgap : ∀ i, (Fintype.card (Bits k) : ℝ) * (τ / 2) ≤
      ∑ b, signBit i b * D i (encode b) b) :
    (Fintype.card (Bits k) : ℝ) * (k * τ ^ 2 / 32) ≤
      (Fintype.card (Bits k) : ℝ) + 2 * log (n + 1) * ∑ b, recordLoss (encode b) := by
  have h := phase_information encode recordWeight recordWeight_pos (recordWeight_sum hn).le
    hsuf hD ht ht' hgap
  apply h.trans
  have hc := sum_le_sum (s := univ) fun b _ => recordWeight_cost hn (encode b)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum] at hc
  exact hc

end Cerny.Phase
