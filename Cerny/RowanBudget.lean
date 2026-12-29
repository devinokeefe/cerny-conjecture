module

public import Cerny.RowanEntropy

/-!
# Rowan (8). Entropy of the record and the overflow

The budget is nonnegative and decreases in expectation under revealing
a draw. The decrease pays for both conditional-mean increments at any
one coordinate chosen before that draw.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Finset Real

variable {Ω Γ T σ : Type*} [Fintype Ω] [Fintype Γ] [Fintype T] [Fintype σ]

def budget (p : FiniteLaw Ω) (A : Ω → T) (R : Ω → σ → ℝ) :=
  (p.transport A).entropy + ∑ x, gap p (fun i => R i x)

theorem budget_nonneg (p : FiniteLaw Ω) (A : Ω → T) {R : Ω → σ → ℝ}
    (hr : ∀ i x, 0 ≤ R i x) : 0 ≤ budget p A R :=
  add_nonneg (p.transport A).entropy_nonneg
    (sum_nonneg fun _ _ => gap_nonneg p (fun i => hr i _))

theorem budget_upper {n : ℕ} (hn : 0 < (n : ℝ)) (p : FiniteLaw Ω)
    (A : Ω → T) {R : Ω → Fin n → ℝ} (hr : ∀ i x, 0 ≤ R i x)
    (hu : ∀ i x, R i x ≤ n) :
    budget p A R ≤ (p.transport A).entropy +
      (2 * log n * p.mean (fun i => ∑ x, R i x) + 1) := by
  apply add_le_add le_rfl
  apply (sum_le_sum (s := univ) fun x _ =>
    gap_bound p hn (fun i => hr i x) (fun i => hu i x)).trans
  rw [sum_add_distrib, ← mul_sum, ← p.mean_sum univ (fun x i => R i x)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_self hn.ne']

theorem budget_split (p : FiniteLaw Ω) (q : FiniteLaw Γ) (A : Ω × Γ → T)
    (R : Ω × Γ → σ → ℝ) :
    budget (p.prod q) A R =
      p.mean (fun i => budget q (fun z => A (i,z)) (fun z => R (i,z))) +
      (((p.prod q).transport A).entropy -
        p.mean (fun i => (q.transport (fun z => A (i,z))).entropy)) +
      ∑ x, gap p (fun i => q.mean (fun z => R (i,z) x)) := by
  simp only [budget, gap_prod, sum_add_distrib, p.mean_add]
  rw [p.mean_sum univ (fun x i => gap q (fun z => R (i,z) x))]
  ring

theorem budget_mono (p : FiniteLaw Ω) (q : FiniteLaw Γ) (A : Ω × Γ → T)
    {R : Ω × Γ → σ → ℝ} (hr : ∀ i x, 0 ≤ R i x) :
    p.mean (fun i => budget q (fun z => A (i,z)) (fun z => R (i,z))) ≤
      budget (p.prod q) A R := by
  rw [budget_split]
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ =>
    gap_nonneg p (fun i => q.mean_nonneg fun z => hr (i,z) _))
  apply le_add_of_nonneg_right
  apply sub_nonneg.mpr
  rw [transport_prod]
  have h := p.entropy_mixture_gain (fun i => q.transport (fun z => A (i,z))) 0
  simpa using h

theorem budget_test (p : FiniteLaw Ω) (q : FiniteLaw Γ) (A : Ω × Γ → T)
    {R : Ω × Γ → σ → ℝ} (hr : ∀ i x, 0 ≤ R i x)
    {f : T → ℝ} {B a : ℝ} (ha : 0 ≤ a) (hf : ∀ t, |f t| ≤ B) (x : σ) :
    p.mean (fun i => budget q (fun z => A (i,z)) (fun z => R (i,z))) +
      a * (p.mean (fun i => |q.mean (fun z => f (A (i,z))) - (p.prod q).mean (fun w => f (A w))|) +
        p.mean (fun i => |q.mean (fun z => R (i,z) x) - (p.prod q).mean (fun w => R w x)|)) ≤
      budget (p.prod q) A R +
        a^2 * (B^2 + (p.prod q).mean (fun w => R w x)) := by
  have hm := record_test p q A ha hf
  let u := fun y i => q.mean (fun z => R (i,z) y)
  have hu (y : σ) (i : Ω) : 0 ≤ u y i := q.mean_nonneg fun z => hr (i,z) y
  have hg := gap_test p (hu x) a
  have hsum := single_le_sum (f := fun y => gap p (u y))
    (fun y _ => gap_nonneg p (hu y)) (mem_univ x)
  rw [budget_split, p.mean_prod q (fun w => R w x)]
  unfold u at hg hsum
  linarith only [hm, hg, hsum]

end Cerny.Rowan
