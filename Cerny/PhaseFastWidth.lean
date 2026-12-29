module

public import Cerny.FanSparse
public import Cerny.PhaseFastCount

/-!
# Fast pair mixing, 2. Counting after a fixed suffix

The excess number of first ancestors adds to exactly the rank loss.
For the second endpoint only the first s preimages are charged.
-/

@[expose] public section

namespace Cerny.FastPair

open Finset

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ]
    (A : DFA ι σ) (R : Finset σ) (v : List ι)

/-- Number of preimages in R under the suffix v. -/
def width (y : σ) := (R.filter fun x => A.evalFrom x v = y).card

theorem width_total : ∑ y, width A R v y = R.card := by
  unfold width
  rw [sum_card_fiberwise_eq_card_filter R univ (fun x => A.evalFrom x v)]
  simp

theorem width_excess :
    ∑ y, (width A R v y - 1) = R.card - (A.act R v).card := by
  have hw (y : σ) : width A R v y - 1 + (if y ∈ A.act R v then 1 else 0) =
      width A R v y := by
    by_cases hy : y ∈ A.act R v
    · rw [ite_eq_left hy]
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact Nat.sub_add_cancel (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩)
    rw [ite_eq_right hy, add_zero]
    have h : width A R v y = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      exact hy (mem_image.mpr ⟨x, hx, he⟩)
    simp [h]
  have he := sum_congr (s₁ := univ) rfl fun y _ => hw y
  rw [sum_add_distrib, width_total, ← sum_filter] at he
  simp only [filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_one] at he
  omega

/-- FP2.1. A bounded nonnegative score through a prescribed word. -/
theorem score_sum {q : ℕ} (h : σ → ℕ) (hb : ∀ y, h y ≤ q^2)
    (ht : ∑ y, h y ≤ Fintype.card σ) (hl : R.card - (A.act R v).card ≤ q)
    (hq : q^3 ≤ Fintype.card σ) :
    ∑ x ∈ R, h (A.evalFrom x v) ≤ 2 * Fintype.card σ := by
  rw [← sum_fiberwise R (fun x => A.evalFrom x v)]
  have hf (y : σ) : ∑ x ∈ R with A.evalFrom x v = y, h (A.evalFrom x v) ≤
      h y + (width A R v y - 1) * q^2 := by
    rw [sum_congr rfl (fun x hx => congrArg h (mem_filter.mp hx).2), sum_const, smul_eq_mul]
    change width A R v y * h y ≤ _
    calc
      _ ≤ (1 + (width A R v y - 1)) * h y := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [add_mul, one_mul]; gcongr; exact hb _
  refine (sum_le_sum (fun y _ => hf y)).trans ?_
  rw [sum_add_distrib, ← sum_mul, width_excess, two_mul]
  exact Nat.add_le_add ht ((Nat.mul_le_mul_right _ hl).trans (by rwa [← pow_succ']))

def firstCost (s : ℕ) (y : σ) : ℕ := s * (width A R v y - 1)
def secondCost (s : ℕ) (y : σ) : ℕ := min s (width A univ v y)

theorem first_bounds {s q : ℕ} (hs : s ≤ q) (h₁ : 1 ≤ q) (hq : q^3 ≤ Fintype.card σ)
    (hl : R.card - (A.act R v).card ≤ q) :
    (∀ y, firstCost A R v s y ≤ q^2) ∧ ∑ y, firstCost A R v s y ≤ Fintype.card σ := by
  unfold firstCost
  have he := (width_excess A R v).trans_le hl
  constructor
  · intro y
    rw [sq]
    exact Nat.mul_le_mul hs ((single_le_sum (f := fun z => width A R v z - 1)
      (fun _ _ => Nat.zero_le _) (mem_univ y)).trans he)
  rw [← mul_sum]
  exact (Nat.mul_le_mul hs he).trans (by rw [← sq]; exact (Nat.pow_le_pow_right h₁ (by decide : 2 ≤ 3)).trans hq)

theorem second_bounds {s q : ℕ} (hs : s ≤ q) (h₁ : 1 ≤ q) :
    (∀ y, secondCost A v s y ≤ q^2) ∧ ∑ y, secondCost A v s y ≤ Fintype.card σ := by
  constructor
  · intro y
    exact (min_le_left _ _).trans (hs.trans (by rw [sq]; simpa using Nat.mul_le_mul_left q h₁))
  exact (sum_le_sum fun y _ => min_le_right s (width A univ v y)).trans_eq
    (by rw [width_total, card_univ])

end Cerny.FastPair
