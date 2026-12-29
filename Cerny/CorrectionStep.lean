module

public import Cerny.CorrectionActive

/-!
# S2(11). Conditional drift for one prepended command

Only an upper bound on each coordinate drift is needed. This allows
clipping at the fixed height j independently at every time.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse.Band

open Finset

variable {σ Ω : Type*} [Fintype σ] [Fintype Ω] {j : ℕ} {θ δ D : ℝ}

def allowance (j : ℕ) (δ : ℝ) := 8 * (j + 1 : ℝ) * δ

theorem step_drift (t : FiniteLaw Ω) {x c : ℝ} {Y : Ω → ℝ}
    (hδ : 0 ≤ δ) (h : t.mean Y - x ≤ δ) (hc : 0 ≤ c) (hc' : c ≤ 8 * (j+1 : ℝ)) :
    t.mean (fun i => c * (Y i - x)) ≤ allowance j δ := by
  rw [t.mul_mean, t.mean_sub, t.mean_const]
  exact (mul_le_mul_of_nonneg_left h hc).trans (mul_le_mul_of_nonneg_right hc' hδ)

theorem step_single (t : FiniteLaw Ω) {x : ℝ} {Y : Ω → ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ j)
    (hδ : 0 ≤ δ) (h : t.mean Y - x ≤ δ) :
    θ * t.mean (fun i => (Y i - x)^2) ≤
      t.mean (fun i => F j θ (Y i)) - F j θ x + allowance j δ := by
  obtain ⟨hr, hr'⟩ := rate_bounds hθ hθ' hx hx'
  have hc := step_drift t hδ h (hx.trans (hx'.trans hr)) hr'
  have he := t.mean_mono fun i => energy_ge j hθ x (Y i)
  simp only [energy, t.mean_add, t.mean_sub, t.mul_mean, t.mean_const] at hc he
  exact he.trans (add_le_add le_rfl hc)

theorem step_product (t : FiniteLaw Ω) {X : σ → ℝ} {Y : Ω → σ → ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hx : ∀ x, 0 ≤ X x) (hx' : ∀ x, X x ≤ j)
    (hδ : 0 ≤ δ) (h : ∀ x, t.mean (fun i => Y i x) - X x ≤ δ) (x y : σ) :
    pair j θ (X x) (X y) ≤ t.mean (fun i => pair j θ (Y i x) (Y i y)) +
      2 * allowance j δ + t.mean (fun i => cost j θ X (Y i) x y) := by
  have hl (a b : σ) := step_drift (j := j) (c := rate j θ (X a) - X b) t hδ (h a)
    (sub_nonneg.mpr ((hx' b).trans (rate_bounds hθ hθ' (hx a) (hx' a)).1))
    ((sub_le_self _ (hx b)).trans (rate_bounds hθ hθ' (hx a) (hx' a)).2)
  have hp := t.le_mean fun i => step_pair (j := j) hθ X (Y i) x y
  rw [t.mean_add, t.mean_add, t.mean_add] at hp
  linarith only [hp, hl x y, hl y x]

theorem step_sum (t : FiniteLaw Ω) {X : σ → ℝ} {Y : Ω → σ → ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hx : ∀ x, 0 ≤ X x) (hx' : ∀ x, X x ≤ j)
    (hδ : 0 ≤ δ) (h : ∀ x, t.mean (fun i => Y i x) - X x ≤ δ)
    (hD : 0 ≤ D) (ha : ∀ i, ((active j θ X (Y i)).card : ℝ) ≤ D) :
    ∑ x, ∑ y, t.mean (fun i => cost j θ X (Y i) x y) ≤
      (2 * D / θ) * (∑ x, (t.mean (fun i => F j θ (Y i x)) - F j θ (X x) + allowance j δ)) := by
  let Z := fun x i => (Y i x - X x)^2
  have hi (i : Ω) :
      ∑ x, ∑ y, cost j θ X (Y i) x y ≤ 2 * D * (∑ x, Z x i) :=
    (sum_cost j θ X (Y i)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ha i) (by norm_num)) (sum_nonneg fun _ _ => sq_nonneg _))
  have hr (x : σ) := t.mean_sum univ (fun y i => cost j θ X (Y i) x y)
  have hs := t.mean_mono hi
  rw [t.mean_sum univ (fun x i => ∑ y, cost j θ X (Y i) x y),
    t.mul_mean, t.mean_sum univ Z] at hs
  simp only [hr] at hs
  apply hs.trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
  have hm := sum_le_sum (s := univ) fun x _ =>
    step_single t hθ hθ' (hx x) (hx' x) hδ (h x)
  rw [← mul_sum] at hm
  rw [mul_assoc, mul_comm _ θ]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem step_account (t : FiniteLaw Ω) {X : σ → ℝ} {Y : Ω → σ → ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hx : ∀ x, 0 ≤ X x) (hx' : ∀ x, X x ≤ j)
    (hδ : 0 ≤ δ) (h : ∀ x, t.mean (fun i => Y i x) - X x ≤ δ)
    (hD : 0 ≤ D) (ha : ∀ i, ((active j θ X (Y i)).card : ℝ) ≤ D) :
    Account (2 * D / θ) (allowance j δ)
      (fun x => F j θ (X x)) (fun x => t.mean fun i => F j θ (Y i x))
      (fun x y => pair j θ (X x) (X y))
      (fun x y => t.mean fun i => pair j θ (Y i x) (Y i y)) := by
  refine ⟨fun x => ?_, fun x y => t.mean fun i => cost j θ X (Y i) x y, ?_, ?_, ?_⟩
  · exact (mul_nonneg hθ.le (t.mean_nonneg fun _ => sq_nonneg _)).trans
      (step_single t hθ hθ' (hx x) (hx' x) hδ (h x))
  · exact fun x y => t.mean_nonneg fun _ => cost_nonneg _ _ _ _ _ _
  · exact step_product t hθ hθ' hx hx' hδ h
  · exact step_sum t hθ hθ' hx hx' hδ h hD ha

end Cerny.Sparse.Band
