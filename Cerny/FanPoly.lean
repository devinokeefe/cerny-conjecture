module

public import Cerny.FanScale

/-!
# Case B, Part 5. A polynomial cost exponent

The finite construction uses only addition, multiplication, and fixed
natural powers of its size parameter. This elementary closure proof
gives one exponent working for every size s at least two.
-/

@[expose] public section

namespace Cerny.Fan

def Growth (f : ℕ → ℕ) : Prop := ∃ k : ℕ, ∀ s : ℕ, 2 ≤ s → f s ≤ s ^ k

namespace Growth

variable {f g : ℕ → ℕ}

theorem fixed (c : ℕ) : Growth (fun _ => c) := by
  refine ⟨c, ?_⟩
  intro s hs
  have h : c < s^c := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [pow_succ]
      have := Nat.mul_le_mul_left (s ^ c) hs
      omega
  exact h.le

theorem self : Growth (fun s => s) := ⟨1, fun _ _ => le_of_eq (pow_one _).symm⟩

theorem mul (hf : Growth f) (hg : Growth g) : Growth (fun s => f s * g s) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  exact ⟨i+j, fun s hs => (Nat.mul_le_mul (hi _ hs) (hj _ hs)).trans_eq (pow_add s i j).symm⟩

theorem add (hf : Growth f) (hg : Growth g) : Growth (fun s => f s + g s) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨i+j+1, ?_⟩
  intro s hs
  change f s + g s ≤ _
  have hs' : 0 < s := by omega
  have h₁ := (hi s hs).trans (Nat.pow_le_pow_right hs' (Nat.le_add_right i j))
  have h₂ := (hj s hs).trans (Nat.pow_le_pow_right hs' (Nat.le_add_left j i))
  rw [pow_succ]
  have := Nat.mul_le_mul_left (s ^ (i+j)) hs
  omega

theorem power (hf : Growth f) (k : ℕ) : Growth (fun s => f s ^ k) := by
  obtain ⟨i, hi⟩ := hf
  exact ⟨i*k, fun s hs => (Nat.pow_le_pow_left (hi s hs) k).trans_eq (pow_mul s i k).symm⟩

theorem width_bound (r : ℕ) : Growth (width r) :=
  ((fixed r).mul ((fixed r).mul self)).add ((fixed r).mul self)

theorem precision_bound (r : ℕ) : Growth (precision r) :=
  (fixed (4*r)).mul (((width_bound r).add (fixed 1)).power (cut r + 1))

theorem intervals_bound (r : ℕ) : Growth (intervals r) := by
  have hp := ((fixed 1).add ((fixed 2).mul (width_bound r))).power (2 * cut r)
  exact (fixed 1).add ((((fixed (4*r)).mul hp).mul (width_bound r)).mul (precision_bound r))

theorem command_bound (r : ℕ) : Growth (command r) :=
  (fixed 1).add (((width_bound r).power 2).mul ((fixed 2).mul self))

theorem reserve_bound (r : ℕ) : Growth (reserve r) := by
  have hc := command_bound r
  exact ((intervals_bound r).mul (hc.add ((fixed (2 * cut r)).mul hc))).add
    ((hc.add ((width_bound r).mul hc)).add (fixed 2))

theorem factor_bound (r : ℕ) : Growth (factor r) := by
  have hu := (fixed 4).mul (reserve_bound r)
  exact (((fixed 2).mul self).add hu).add
    (((fixed 1).add (((width_bound r).add (fixed 1)).mul hu)).add (fixed 1))

/-- B5.2.11. One polynomial exponent works for all s at fixed r. -/
theorem cost_bound (r : ℕ) : Growth (cost r) := by
  have hp := (factor_bound r).power (cut r)
  have hu := (fixed (cut r)).mul hp
  exact ((fixed 1).add (hu.add hu)).add hp

end Growth

end Cerny.Fan
