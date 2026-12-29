module

public import Cerny.FiniteLaw

/-!
# Case B, §8.2. Selecting a chart with few rare pairs

A repeated occurrence of the same output is counted with its multiplicity.
The chosen index depends only on the unshifted kernel and the chart law.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ Ω : Type*} [Fintype Ω]

/-- Weighted co-occurrence of two labels on a random chart. -/
def pairMass (p : FiniteLaw Ω) (c : Ω → σ → ℝ) (x y : σ) : ℝ :=
  p.mean fun i => c i x * c i y

variable [Fintype σ]

/-- Row mass from pairs with co-occurrence below the square threshold. -/
def rareRow (p : FiniteLaw Ω) (c : Ω → σ → ℝ) (K : σ → σ → ℝ)
    (β : ℝ) (i : Ω) (x : σ) : ℝ :=
  ∑ y, c i y * (K x y * flag (pairMass p c x y < β^2))

variable (p : FiniteLaw Ω) {c : Ω → σ → ℝ} {K : σ → σ → ℝ}
    {β κ : ℝ}

/-- B8.2.4. Weighted column sums of the co-occurrences. -/
theorem pairMass_column (hc : ∀ i x, 0 ≤ c i x)
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ i x, (∑ y, c i y * K x y) ≤ κ) (y : σ) :
    ∑ x, pairMass p c x y * K x y ≤ (p.mean fun i => c i y) * κ := by
  unfold pairMass
  simp only [← p.mean_mul]
  rw [← p.mean_sum]
  apply p.mean_mono
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrow i y) (hc i y))
  rw [Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro x _
  rw [hsym x y]
  ring

/-- B8.2.5. Split each column according to its expected multiplicity. -/
theorem rare_column (hc : ∀ i x, 0 ≤ c i x) (hK : ∀ x y, 0 ≤ K x y)
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ i x, (∑ y, c i y * K x y) ≤ κ)
    (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (y : σ) :
    ∑ x, pairMass p c x y * (K x y * flag (pairMass p c x y < β^2)) ≤
      β * κ + β * ∑ x, (p.mean fun i => c i y) * K x y := by
  have hy := p.mean_nonneg (fun i => hc i y)
  by_cases h : (p.mean fun i => c i y) < β
  · have hr := mul_nonneg hβ (Finset.sum_nonneg (s := Finset.univ)
      (f := fun x => (p.mean fun i => c i y) * K x y)
      (fun x _ => mul_nonneg hy (hK x y)))
    refine le_trans ?_ (le_add_of_nonneg_right hr)
    refine le_trans ?_ ((pairMass_column p hc hsym hrow y).trans
      (mul_le_mul_of_nonneg_right h.le hκ))
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (hK x y) (flag_le_one _))
      (p.mean_nonneg (fun i => mul_nonneg (hc i x) (hc i y)))
  · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hβ hκ))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_assoc β]
    by_cases hr : pairMass p c x y < β^2
    · rw [flag_of_true hr, mul_one]
      rw [sq] at hr
      exact mul_le_mul_of_nonneg_right
        (hr.le.trans (mul_le_mul_of_nonneg_left (le_of_not_gt h) hβ)) (hK x y)
    · rw [flag_of_false hr, mul_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hβ hy) (hK x y)

/-- B8.2.6. One unshifted draw has small total contribution from all rare
pairs, with the double occurrence count charged only once. -/
theorem exists_rare_chart (hc : ∀ i x, 0 ≤ c i x) (hK : ∀ x y, 0 ≤ K x y)
    (hsym : ∀ x y, K x y = K y x)
    (hrow : ∀ i x, (∑ y, c i y * K x y) ≤ κ) (hβ : 0 ≤ β) (hκ : 0 ≤ κ) :
    ∃ i, (∑ x, c i x * rareRow p c K β i x) ≤
      (Fintype.card σ : ℝ) * (2 * β * κ) := by
  obtain ⟨i, hi⟩ := p.exists_le_mean fun i => ∑ x, c i x * rareRow p c K β i x
  refine ⟨i, hi.trans ?_⟩
  simp only [rareRow, Finset.mul_sum, ← mul_assoc, p.mean_sum, p.mean_mul]
  rw [Finset.sum_comm]
  have hcol := Finset.sum_le_sum (s := Finset.univ)
    (fun y _ => rare_column p hc hK hsym hrow hβ hκ y)
  unfold pairMass at hcol
  simp only [← mul_assoc] at hcol
  refine hcol.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_comm]
  have hsum (x : σ) : (∑ y, (p.mean fun i => c i y) * K x y) ≤ κ := by
    simp only [← p.mean_mul, ← p.mean_sum]
    exact p.mean_le (fun i => hrow i x)
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun x _ => hsum x) hβ)) ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact le_of_eq (by ring)

end Cerny
