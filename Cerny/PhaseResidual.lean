module

public import Cerny.PhaseLeverage
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Tactic.Linarith

/-!
# B.2. Quadratic perturbations under all translations

For each fixed translation the mean loss gap bounds every perturbation.
A leverage estimate turns this into *individual* error bounds, simultaneous
over translations and directions. Neither an inverse matrix nor an attainment
claim for the maximum is needed.
-/

@[expose] public section

namespace Cerny.Phase

open Finset

/-- B.2.16. The discriminant argument includes the case H = 0. -/
theorem residual_square {B H Δ : ℝ} (h : ∀ s : ℝ, 2 * s * B - s ^ 2 * H ≤ Δ) :
    B ^ 2 ≤ Δ * H := by
  have hd := discrim_le_zero (a := H) (b := -2 * B) (c := Δ)
    (fun s => by linarith [h s])
  unfold discrim at hd
  linarith

lemma residual_bound {B H p R : ℝ} (hp : 0 ≤ p) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (h : p * B ^ 2 ≤ R * (2 * H)) : p * (2 * B - H) ≤ R * 2 := by
  have hsq : (2 * p * B) ^ 2 ≤ (p * H + 2 * R) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left h hp, sq_nonneg (p * H - 2 * R)]
  have hle : 2 * p * B ≤ p * H + 2 * R :=
    (le_abs_self _).trans ((sq_le_sq.mp hsq).trans (abs_of_nonneg (by positivity)).le)
  linarith

variable {I J G C : Type*} [Fintype I] [Fintype J]

/-- B.2.17. For each column i an error is fixed before g and the direction x.
The combined error is charged only the feature dimension, here |J|. -/
theorem residual_uniform (v : J → I → ℝ) (c : G → C → J → ℝ)
    (p : I → ℝ) (B H : G → C → I → ℝ) (E : G → C → ℝ) (Δ : G → I → ℝ) (Λ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hH : ∀ g x i, 0 ≤ H g x i)
    (hlo : ∀ g x i, H g x i ≤ E g x) (hhi : ∀ g x i, E g x ≤ 2 * H g x i)
    (hlin : ∀ g x i, ∑ j, c g x j * v j i = B g x i)
    (hΔ : ∀ g i, 0 ≤ Δ g i)
    (hgap : ∀ g x i (s : ℝ), 2 * s * B g x i - s ^ 2 * H g x i ≤ Δ g i)
    (hΛ : 0 ≤ Λ) (hsum : ∀ g, ∑ i, p i * Δ g i ≤ Λ) :
    ∃ e : I → ℝ, (∀ i, 0 ≤ e i) ∧ ∑ i, e i ≤ Fintype.card J * (2 * Λ) ∧
      ∀ g x i, p i * (2 * B g x i - H g x i) ≤ e i := by
  obtain ⟨ℓ, hℓ, hcard, hlev⟩ := weighted_leverage v p hp
  refine ⟨fun i => ℓ i * Λ * 2, fun i => mul_nonneg (mul_nonneg (hℓ i) hΛ) (by norm_num),
    ?_, ?_⟩
  · rw [← sum_mul, ← sum_mul, mul_assoc, mul_comm Λ]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  intro g x i
  apply residual_bound (hp i) (hH g x i) (mul_nonneg (hℓ i) hΛ)
  have hE := (hH g x i).trans (hlo g x i)
  have h₁ := hlev (c g x) i
  simp_rw [hlin] at h₁
  have h₂ : ∑ a, p a * (B g x a) ^ 2 ≤ Λ * E g x := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (hsum g) hE)
    rw [sum_mul]
    apply sum_le_sum
    intro a _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((residual_square (hgap g x a)).trans
      (mul_le_mul_of_nonneg_left (hlo g x a) (hΔ g a))) (hp a)
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₂ (hℓ i))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hhi g x i) (mul_nonneg (hℓ i) hΛ)

end Cerny.Phase
