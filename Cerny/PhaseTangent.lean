module

public import Cerny.PhaseLeverage
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# B.2. Scalar losses under all translations

Use a scalar tangent parameter in [0,1]. Its intercept cost alone ensures
a useful slope at each sufficiently large auxiliary scale. The choice of
that scale uses the old loss and is fixed before translation.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset

def ridge (δ y : ℝ) : ℝ := -y + y ^ 2 / (4 * (δ + y))

def slope (u : ℝ) : ℝ := 3 / 4 + (1 - u) ^ 2 / 4

def tangent (δ u y : ℝ) : ℝ := -slope u * y - δ * u ^ 2 / 4

def tangentError (δ u y : ℝ) : ℝ := (1 - u) * y - δ * u

lemma slope_ge (u : ℝ) : 3 / 4 ≤ slope u := by
  unfold slope
  linarith [sq_nonneg (1 - u)]

lemma slope_le {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) : slope u ≤ 1 := by
  unfold slope
  nlinarith

lemma tangent_nonpos {δ u y : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y) :
    tangent δ u y ≤ 0 := by
  have h := mul_nonneg (by linarith [slope_ge u] : 0 ≤ slope u) hy
  unfold tangent
  linarith [mul_nonneg hδ (sq_nonneg u)]

/-- B.2.13. The scalar error can be measured without dividing by a slope. -/
theorem tangent_gap {δ u y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) :
    tangentError δ u y ^ 2 = 4 * (δ + y) * (ridge δ y - tangent δ u y) := by
  have hp : 0 < δ + y := by linarith
  unfold tangentError ridge tangent slope
  field_simp
  ring

lemma tangent_exact {δ y : ℝ} (hδ : 0 < δ) (hy : 0 ≤ y) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ tangent δ u y = ridge δ y := by
  have hp : 0 < δ + y := by linarith
  refine ⟨y / (δ + y), div_nonneg hy hp.le, (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  have hzero : tangentError δ (y / (δ + y)) y = 0 := by
    unfold tangentError
    field_simp
    ring
  have h := tangent_gap (u := y / (δ + y)) hδ hy
  rw [hzero, zero_pow (by decide : 2 ≠ 0)] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by positivity))).symm

/-- B.2.14. At a near-maximizer the intercept bounds u. q is the old base
square and e the tolerance in this one component. -/
theorem small_tangent {δ u q e L : ℝ}
    (hδ : 0 < δ) (hlarge : 32 * (q + e) ≤ δ)
    (hl : -e ≤ L) (hu : L ≤ q - δ * u ^ 2 / 4) : u ≤ 1 / 2 := by
  by_contra! h
  have ht : 1 / 4 < u ^ 2 := by nlinarith
  linarith [mul_lt_mul_of_pos_left ht hδ]

/-- The translated input is controlled by its tangent error on the
scale fixed by the original loss. -/
lemma tangent_scale_bound {δ u y : ℝ} (hδ : 0 < δ) (hu : u ≤ 1 / 2) (hy : 0 ≤ y) :
    y ≤ 2 * δ + 24 * tangentError δ u y ^ 2 / (δ + y) := by
  have hp : 0 < δ + y := by linarith
  rcases le_total y (2 * δ) with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have h₁ : y / 4 ≤ tangentError δ u y := by
    unfold tangentError
    nlinarith [mul_le_mul_of_nonneg_right hu hp.le]
  have h₂ : (y / 4) ^ 2 ≤ tangentError δ u y ^ 2 :=
    pow_le_pow_left₀ (by positivity) h₁ _
  apply le_trans _ (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * δ))
  rw [le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right h hy]

lemma tangent_error_weight {p δ u y M Δ : ℝ}
    (hp : 0 ≤ p) (hδ : 0 < δ) (hy : 0 ≤ y) (hM : y ≤ M) (hΔ : 0 ≤ Δ)
    (hgap : ridge δ y - tangent δ u y ≤ Δ) :
    p / (δ + M) * tangentError δ u y ^ 2 ≤ 4 * (p * Δ) := by
  have hpos : 0 < δ + M := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos, tangent_gap hδ hy]
  have h₁ := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 4 * (δ + y))
  have h₂ := mul_le_mul_of_nonneg_right
    (show 4 * (δ + y) ≤ 4 * (δ + M) by linarith) hΔ
  linarith [mul_le_mul_of_nonneg_left (h₁.trans h₂) hp]

variable {I J G : Type*} [Fintype I] [Fintype J]

/-- B.2.15. Simultaneous scalar estimate. The total gap is bounded separately
for each fixed translation g. The selected maximizing translation may vary
with the datum and cell i. J will have n+1 coordinates. -/
theorem scalar_uniform (v : J → I → ℝ) (c : G → J → ℝ)
    (p δ u : I → ℝ) (y Δ : G → I → ℝ) (pick : I → G) (Λ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hδ : ∀ i, 0 < δ i) (hu : ∀ i, u i ≤ 1 / 2)
    (hy : ∀ g i, 0 ≤ y g i) (hmax : ∀ g i, y g i ≤ y (pick i) i)
    (hlin : ∀ g i, ∑ j, c g j * v j i = tangentError (δ i) (u i) (y g i))
    (hΔ : ∀ g i, 0 ≤ Δ g i)
    (hgap : ∀ g i, ridge (δ i) (y g i) - tangent (δ i) (u i) (y g i) ≤ Δ g i)
    (hΛ : 0 ≤ Λ) (hsum : ∀ g, ∑ i, p i * Δ g i ≤ Λ) :
    ∑ i, p i * y (pick i) i ≤ 2 * (∑ i, p i * δ i) + Fintype.card J * (96 * Λ) := by
  let w (i : I) := p i / (δ i + y (pick i) i)
  have hw (i : I) : 0 ≤ w i := div_nonneg (hp i) (add_nonneg (hδ i).le (hy _ _))
  obtain ⟨ℓ, hℓ, hcard, hlev⟩ := weighted_leverage v w hw
  have hpoint (i : I) : p i * y (pick i) i ≤ 2 * (p i * δ i) + ℓ i * (96 * Λ) := by
    let g := pick i
    have h₁ := hlev (c g) i
    simp_rw [hlin] at h₁
    have h₂ : ∑ a, w a * tangentError (δ a) (u a) (y g a) ^ 2 ≤ 4 * Λ := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (hsum g) (show (0 : ℝ) ≤ 4 by norm_num))
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      exact tangent_error_weight (hp a) (hδ a) (hy g a) (hmax g a) (hΔ g a) (hgap g a)
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (hℓ i))
    calc
      _ ≤ p i * (2 * δ i + 24 * tangentError (δ i) (u i) (y g i) ^ 2 / (δ i + y g i)) :=
        mul_le_mul_of_nonneg_left (tangent_scale_bound (hδ i) (hu i) (hy g i)) (hp i)
      _ = 2 * (p i * δ i) + 24 * (w i * tangentError (δ i) (u i) (y g i) ^ 2) := by
        unfold w g
        ring
      _ ≤ _ := by linarith
  apply (sum_le_sum (s := univ) fun i _ => hpoint i).trans
  rw [sum_add_distrib, ← mul_sum, ← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (by positivity))

end Cerny.Phase
