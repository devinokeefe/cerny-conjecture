module

public import Cerny.RowanBudget

/-!
# Rowan (8). An information gain at one marked coordinate

A bounded observed value and nonnegative overflow estimate the current
coordinate to additive error e, both now and after one draw. Their
increments therefore witness the observed motion up to 2e. The entropy
tests charge their mean absolute increments with one fixed coefficient.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

variable {Ω Γ T σ : Type*} [Fintype Ω] [Fintype Γ] [Fintype T] [Fintype σ]

theorem motion (p : FiniteLaw Ω) {x d r e : ℝ} {X D R : Ω → ℝ}
    (h₀ : |d + r - x| ≤ e) (h : ∀ i, |D i + R i - X i| ≤ e) :
    p.mean (fun i => |X i - x|) ≤
      p.mean (fun i => |D i - d|) + p.mean (fun i => |R i - r|) + 2*e := by
  rw [← p.mean_add, ← p.mean_const (2*e), ← p.mean_add]
  apply p.mean_mono
  intro i
  have h₁ := abs_le.mp (h i)
  have h₂ := abs_le.mp h₀
  have hd := abs_le.mp (le_refl |D i - d|)
  have hr := abs_le.mp (le_refl |R i - r|)
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, hd, hr]

theorem witness_gain (p : FiniteLaw Ω) (q : FiniteLaw Γ) (A : Ω × Γ → T)
    {R : Ω × Γ → σ → ℝ} (hr : ∀ i x, 0 ≤ R i x)
    {f : T → ℝ} {B a e z s : ℝ} {Z : Ω → ℝ}
    (ha : 0 ≤ a) (hf : ∀ t, 0 ≤ f t ∧ f t ≤ B) (x : σ)
    (hz : z ≤ B) (hs : s ≤ p.mean (fun i => |Z i - z|))
    (he : e ≤ 1) (he' : 4 * e ≤ s)
    (hsmall : 4 * a * (B^2 + B + 1) ≤ s)
    (hnow : |(p.prod q).mean (fun w => f (A w)) +
      (p.prod q).mean (fun w => R w x) - z| ≤ e)
    (hafter : ∀ i, |q.mean (fun w => f (A (i,w))) + q.mean (fun w => R (i,w) x) - Z i| ≤ e) :
    p.mean (fun i => budget q (fun w => A (i,w)) (fun w => R (i,w))) + a*s/4 ≤
      budget (p.prod q) A R := by
  have ht := budget_test p q A hr ha
    (fun t => (abs_of_nonneg (hf t).1).trans_le (hf t).2) x
  have hd := (p.prod q).mean_nonneg (fun w => (hf (A w)).1)
  have h₁ : (p.prod q).mean (fun w => R w x) ≤ B + 1 := by
    linarith only [hd, (abs_le.mp hnow).2, hz, he]
  have hm := hs.trans (motion p hnow hafter)
  linarith only [ht, mul_le_mul_of_nonneg_left hm ha, mul_le_mul_of_nonneg_left he' ha,
    mul_le_mul_of_nonneg_left hsmall ha, mul_le_mul_of_nonneg_left h₁ (sq_nonneg a)]

end Cerny.Rowan
