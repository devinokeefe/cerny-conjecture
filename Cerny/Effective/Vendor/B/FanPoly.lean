module

public import Cerny.FanScale

/-!
# Case B, Part 5. A polynomial cost exponent

The finite construction uses only addition, multiplication, and fixed
natural powers of its size parameter. This elementary closure proof
gives one exponent working for every size s at least two.

Modified copy: `Growth f = ∃ k, …` becomes `GrowthAt f k` with the exponent `k`
as an argument, and each closure lemma names its exponent (`widthExp`, …,
`costExp`), computed by the closure rules `fixed c ↦ c`, `self ↦ 1`,
`mul ↦ i + j`, `add ↦ i + j + 1`, `power k ↦ i * k`.
-/

@[expose] public section

namespace Cerny.Effective.Fan

open Cerny Cerny.Fan

/-- `f s ≤ s^k` for every `s ≥ 2`. -/
def GrowthAt (f : ℕ → ℕ) (k : ℕ) : Prop := ∀ s : ℕ, 2 ≤ s → f s ≤ s ^ k

namespace GrowthAt

variable {f g : ℕ → ℕ} {i j : ℕ}

theorem fixed (c : ℕ) : GrowthAt (fun _ => c) c := by
  intro s hs
  have h : c < s^c := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul_left (s ^ c) hs
      omega
  exact h.le

theorem self : GrowthAt (fun s => s) 1 := fun _ _ => le_of_eq (pow_one _).symm

theorem mul (hf : GrowthAt f i) (hg : GrowthAt g j) :
    GrowthAt (fun s => f s * g s) (i + j) :=
  fun s hs => (Nat.mul_le_mul (hf _ hs) (hg _ hs)).trans_eq (pow_add s i j).symm

theorem add (hf : GrowthAt f i) (hg : GrowthAt g j) :
    GrowthAt (fun s => f s + g s) (i + j + 1) := by
  intro s hs
  change f s + g s ≤ _
  have hs' : 0 < s := by omega
  have h₁ := (hf s hs).trans (Nat.pow_le_pow_right hs' (Nat.le_add_right i j))
  have h₂ := (hg s hs).trans (Nat.pow_le_pow_right hs' (Nat.le_add_left j i))
  rw [pow_succ]
  have := Nat.mul_le_mul_left (s ^ (i+j)) hs
  omega

theorem power (hf : GrowthAt f i) (k : ℕ) : GrowthAt (fun s => f s ^ k) (i * k) :=
  fun s hs => (Nat.pow_le_pow_left (hf s hs) k).trans_eq (pow_mul s i k).symm

/-- Exponent of `width r`. -/
def widthExp (r : ℕ) : ℕ := r + (r + 1) + (r + 1) + 1

theorem width_bound (r : ℕ) : GrowthAt (width r) (widthExp r) :=
  ((fixed r).mul ((fixed r).mul self)).add ((fixed r).mul self)

/-- Exponent of `precision r`. -/
def precisionExp (r : ℕ) : ℕ := 4 * r + (widthExp r + 1 + 1) * (cut r + 1)

theorem precision_bound (r : ℕ) : GrowthAt (precision r) (precisionExp r) :=
  (fixed (4*r)).mul (((width_bound r).add (fixed 1)).power (cut r + 1))

/-- Exponent of `intervals r`. -/
def intervalsExp (r : ℕ) : ℕ :=
  1 + (4 * r + (1 + (2 + widthExp r) + 1) * (2 * cut r) + widthExp r + precisionExp r) + 1

theorem intervals_bound (r : ℕ) : GrowthAt (intervals r) (intervalsExp r) := by
  have hp := ((fixed 1).add ((fixed 2).mul (width_bound r))).power (2 * cut r)
  exact (fixed 1).add ((((fixed (4*r)).mul hp).mul (width_bound r)).mul (precision_bound r))

/-- Exponent of `command r`. -/
def commandExp (r : ℕ) : ℕ := 1 + (widthExp r * 2 + (2 + 1)) + 1

theorem command_bound (r : ℕ) : GrowthAt (command r) (commandExp r) :=
  (fixed 1).add (((width_bound r).power 2).mul ((fixed 2).mul self))

/-- Exponent of `reserve r`. -/
def reserveExp (r : ℕ) : ℕ :=
  intervalsExp r + (commandExp r + (2 * cut r + commandExp r) + 1) +
    (commandExp r + (widthExp r + commandExp r) + 1 + 2 + 1) + 1

theorem reserve_bound (r : ℕ) : GrowthAt (reserve r) (reserveExp r) := by
  have hc := command_bound r
  have h := ((intervals_bound r).mul (hc.add ((fixed (2 * cut r)).mul hc))).add
    ((hc.add ((width_bound r).mul hc)).add (fixed 2))
  exact h

/-- Exponent of `factor r`. -/
def factorExp (r : ℕ) : ℕ :=
  2 + 1 + (4 + reserveExp r) + 1 +
    (1 + (widthExp r + 1 + 1 + (4 + reserveExp r)) + 1 + 1 + 1) + 1

theorem factor_bound (r : ℕ) : GrowthAt (factor r) (factorExp r) := by
  have hu := (fixed 4).mul (reserve_bound r)
  have h := (((fixed 2).mul self).add hu).add
    (((fixed 1).add (((width_bound r).add (fixed 1)).mul hu)).add (fixed 1))
  exact h

/-- Exponent of `cost r`. -/
def costExp (r : ℕ) : ℕ :=
  1 + (cut r + factorExp r * cut r + (cut r + factorExp r * cut r) + 1) + 1 +
    factorExp r * cut r + 1

/-- B5.2.11. One polynomial exponent works for all s at fixed r. -/
theorem cost_bound (r : ℕ) : GrowthAt (cost r) (costExp r) := by
  have hp := (factor_bound r).power (cut r)
  have hu := (fixed (cut r)).mul hp
  have h := ((fixed 1).add (hu.add hu)).add hp
  exact h

end GrowthAt

end Cerny.Effective.Fan
