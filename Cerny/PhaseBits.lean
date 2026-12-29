module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# B.4. Information carried by decodable phase outputs

Every branch is a fair bit. Its decoder may see the entire final record
and all strictly later bits. For a fixed candidate record, multiplying
the one-bit likelihood factors in reverse chronological order has mean one.
The proof pairs bit strings by flipping a single bit. It never conditions
on an event of probability zero. An explicit code weight will bound the
information from above.

This finite-sum proof replaces conditional entropy and Pinsker in Part 4.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset Real

variable {k : ℕ} {Z : Type*}

abbrev Bits (k : ℕ) := Fin k → Bool

/-- Rademacher variable attached to slot i. -/
def signBit (i : Fin k) (b : Bits k) : ℝ := if b i then 1 else -1

/-- Flip just bit i. -/
def flipBit (i : Fin k) : Equiv.Perm (Bits k) where
  toFun b := fun j => if j = i then !(b j) else b j
  invFun b := fun j => if j = i then !(b j) else b j
  left_inv b := by funext j; by_cases h : j = i <;> simp [h]
  right_inv b := by funext j; by_cases h : j = i <;> simp [h]

@[simp] lemma flipBit_apply (i : Fin k) (b : Bits k) (j : Fin k) :
    flipBit i b j = if j = i then !(b j) else b j := rfl

@[simp] lemma signBit_flip (i : Fin k) (b : Bits k) :
    signBit i (flipBit i b) = -signBit i b := by
  cases h : b i <;> simp [signBit, h]

lemma signBit_flip_ne {i j : Fin k} (h : j ≠ i) (b : Bits k) :
    signBit j (flipBit i b) = signBit j b := by
  simp [signBit, h]

/-- Decoders use only the given record and the suffix strictly after i. -/
def SuffixDecoder (D : Fin k → Z → Bits k → ℝ) : Prop :=
  ∀ i z b c, (∀ j, i < j → b j = c j) → D i z b = D i z c

lemma SuffixDecoder.flip {D : Fin k → Z → Bits k → ℝ} (hD : SuffixDecoder D)
    {i j : Fin k} (h : i ≤ j) (z : Z) (b : Bits k) :
    D j z (flipBit i b) = D j z b := by
  apply hD
  intro a ha
  simp [(lt_of_le_of_lt h ha).ne']

/-- One likelihood factor for a fixed hypothetical record. -/
def factor (r : ℝ) (D : Fin k → Z → Bits k → ℝ) (z : Z) (b : Bits k) (i : Fin k) :=
  1 + r * (signBit i b * D i z b)

/-- B.4.1. Exact normalization by reversing the order of fair bits.
The record z stays fixed while b ranges over all strings. -/
theorem factor_normalized (r : ℝ) {D : Fin k → Z → Bits k → ℝ}
    (hD : SuffixDecoder D) (z : Z) (s : Finset (Fin k)) :
    ∑ b, ∏ i ∈ s, factor r D z b i = (Fintype.card (Bits k) : ℝ) := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s hi ih =>
    have hnot : i ∉ s := fun h => (lt_irrefl i) (hi i h)
    let L (b : Bits k) := ∏ j ∈ s, factor r D z b j
    have hL (b : Bits k) : L (flipBit i b) = L b := by
      apply prod_congr rfl
      intro j hj
      rw [factor, factor, signBit_flip_ne (hi j hj).ne', hD.flip (hi j hj).le]
    let g (b : Bits k) := (r * (signBit i b * D i z b)) * L b
    have hg (b : Bits k) : g (flipBit i b) = -g b := by
      simp [g, hL b, hD.flip (le_refl i)]
    have hz : ∑ b, g b = 0 := by
      have h := Equiv.sum_comp (flipBit i) g
      simp_rw [hg, sum_neg_distrib] at h
      linarith
    calc
      _ = ∑ b, (L b + g b) := by
        apply sum_congr rfl
        intro b _
        rw [prod_insert hnot]
        change (1 + r * (signBit i b * D i z b)) * L b = _
        rw [add_mul, one_mul]
      _ = _ := by rw [sum_add_distrib, hz, add_zero]; exact ih

/-- B.4.2. The half-interval logarithm estimate used for one fair bit. -/
lemma log_factor_lower {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (hx : |x| ≤ 1) :
    r * x - 2 * r ^ 2 ≤ log (1 + r * x) := by
  have ha : |r * x| ≤ r := by
    rw [abs_mul, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hx hr).trans (mul_one r).le
  have hl : 1 / 2 ≤ 1 + r * x := by linarith [(abs_le.mp ha).1]
  have hp : 0 < 1 + r * x := by linarith
  have hs : (r * x) ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs (r * x)]
    exact pow_le_pow_left₀ (abs_nonneg _) ha _
  apply le_trans _ (one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg r)]

lemma score_abs (D : Fin k → Z → Bits k → ℝ) (hD : ∀ i z b, |D i z b| ≤ 1)
    (z : Z) (b : Bits k) (i : Fin k) : |signBit i b * D i z b| ≤ 1 := by
  cases h : b i <;> simpa [signBit, h] using hD i z b


lemma factor_pos {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    {D : Fin k → Z → Bits k → ℝ} (hD : ∀ i z b, |D i z b| ≤ 1)
    (z : Z) (b : Bits k) (i : Fin k) : 0 < factor r D z b i := by
  have h := (abs_le.mp (score_abs D hD z b i)).1
  unfold factor
  linarith [mul_le_mul_of_nonneg_left h hr]

/-- B.4.3. On the true record a signed prediction advantage τ/2 at every bit
forces the indicated lower bound on total logarithmic likelihood. -/
theorem factor_growth (encode : Bits k → Z) {D : Fin k → Z → Bits k → ℝ}
    (hD : ∀ i z b, |D i z b| ≤ 1) {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hgap : ∀ i, (Fintype.card (Bits k) : ℝ) * (τ / 2) ≤
      ∑ b, signBit i b * D i (encode b) b) :
    (Fintype.card (Bits k) : ℝ) * (k * τ ^ 2 / 32) ≤
      ∑ b, log (∏ i, factor (τ / 8) D (encode b) b i) := by
  let r := τ / 8
  have hr : 0 ≤ r := by unfold r; linarith
  have hr' : r ≤ 1 / 2 := by unfold r; linarith
  let M : ℝ := Fintype.card (Bits k)
  have hcoord (i : Fin k) : M * (τ ^ 2 / 32) ≤
      ∑ b, log (factor r D (encode b) b i) := by
    calc
      _ = r * (M * (τ / 2)) - M * (2 * r ^ 2) := by unfold r; ring
      _ ≤ r * (∑ b, signBit i b * D i (encode b) b) - M * (2 * r ^ 2) :=
        sub_le_sub (mul_le_mul_of_nonneg_left (hgap i) hr) le_rfl
      _ = ∑ b, (r * (signBit i b * D i (encode b) b) - 2 * r ^ 2) := by
        rw [sum_sub_distrib, mul_sum, sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun b _ => log_factor_lower hr hr' (score_abs D hD (encode b) b i)
  calc
    _ = ∑ _ : Fin k, M * (τ ^ 2 / 32) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold M
      ring
    _ ≤ ∑ i, ∑ b, log (factor r D (encode b) b i) := sum_le_sum fun i _ => hcoord i
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      exact (Real.log_prod fun i _ => (factor_pos hr hr' hD (encode b) b i).ne').symm

/-- B.4.4. A record indexed by Z pays for the log likelihood with its code cost.
Only normalization at fixed z is used. The encoded value may depend on every bit. -/
theorem log_likelihood_le_code {X : Type*} [Fintype X] [Fintype Z]
    (encode : X → Z) (q : Z → ℝ) (hq : ∀ z, 0 < q z) (hqs : ∑ z, q z ≤ 1)
    (L : Z → X → ℝ) (hL : ∀ z x, 0 < L z x)
    (hLs : ∀ z, ∑ x, L z x = Fintype.card X) :
    ∑ x, log (L (encode x) x) ≤ ∑ x, -log (q (encode x)) := by
  have hprod : ∑ x, q (encode x) * L (encode x) x ≤ (Fintype.card X : ℝ) := by
    calc
      _ ≤ ∑ x, ∑ z, q z * L z x := by
        refine sum_le_sum fun x _ => single_le_sum (f := fun z => q z * L z x)
          (fun z _ => mul_nonneg (hq z).le (hL z x).le) (mem_univ (encode x))
      _ = (∑ z, q z) * Fintype.card X := by
        rw [sum_comm, sum_mul]
        apply sum_congr rfl
        intro z _
        rw [← mul_sum, hLs]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hqs (Nat.cast_nonneg _)).trans (one_mul _).le
  have hsum : ∑ x, (log (q (encode x)) + log (L (encode x) x)) ≤
      ∑ x, (q (encode x) * L (encode x) x - 1) := by
    apply sum_le_sum
    intro x _
    rw [← log_mul (hq _).ne' (hL _ _).ne']
    exact log_le_sub_one_of_pos (mul_pos (hq _) (hL _ _))
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
  rw [sum_neg_distrib]
  linarith

/-- B.4.5. Finite conditioning inequality. No independence is requested between
the true record and the bits. Only the decoder's use of its bit input is restricted. -/
theorem phase_information [Fintype Z]
    (encode : Bits k → Z) (q : Z → ℝ) (hq : ∀ z, 0 < q z) (hqs : ∑ z, q z ≤ 1)
    {D : Fin k → Z → Bits k → ℝ} (hsuf : SuffixDecoder D)
    (hD : ∀ i z b, |D i z b| ≤ 1) {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hgap : ∀ i, (Fintype.card (Bits k) : ℝ) * (τ / 2) ≤
      ∑ b, signBit i b * D i (encode b) b) :
    (Fintype.card (Bits k) : ℝ) * (k * τ ^ 2 / 32) ≤
      ∑ b, -log (q (encode b)) := by
  apply (factor_growth encode hD ht ht' hgap).trans
  have h₁ : 0 ≤ τ / 8 := by linarith
  have h₂ : τ / 8 ≤ 1 / 2 := by linarith
  exact log_likelihood_le_code encode q hq hqs (fun z b => ∏ i, factor (τ / 8) D z b i)
    (fun z b => prod_pos fun i _ => factor_pos h₁ h₂ hD z b i)
    (fun z => factor_normalized (τ / 8) hsuf z univ)

end Cerny.Phase
