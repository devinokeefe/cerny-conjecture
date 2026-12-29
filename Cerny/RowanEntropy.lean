module

public import Cerny.RowanInput

/-!
# Rowan (8). Linear entropy tests

The entropy remainder controls a scalar nonnegative density even if it
is unbounded, and a bounded observable of a finite displayed record.
The two estimates use the same linear parameter.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Finset Real

variable {Ω Γ T : Type*} [Fintype Ω] [Fintype Γ] [Fintype T]

def gap (p : FiniteLaw Ω) (r : Ω → ℝ) :=
  p.mean (fun i => r i * log (r i)) - p.mean r * log (p.mean r)

theorem gap_test (p : FiniteLaw Ω) {r : Ω → ℝ} (hr : ∀ i, 0 ≤ r i) (a : ℝ) :
    a * p.mean (fun i => |r i - p.mean r|) ≤ gap p r + a^2 * p.mean r := by
  let m := p.mean r
  have hgap : p.mean (fun i => a * |r i - m| - r i * log (r i)) ≤
      p.mean (fun i => m - r i - r i * log m + a^2 / 2 * (r i + m)) := by
    apply sum_le_sum
    intro i _
    rcases (p.nonneg i).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ h.le
    have hm : 0 < r i → 0 < m := fun hi =>
      (mul_pos h hi).trans_le (single_le_sum (f := fun l => p.wt l * r l)
        (fun l _ => mul_nonneg (p.nonneg _) (hr _)) (mem_univ i))
    have hz := FiniteLaw.abs_log_test (hr i) (p.mean_nonneg hr) hm a
    dsimp only [m] at hz ⊢
    linarith only [hz]
  simp only [p.mean_sub, p.mean_add, p.mean_const, p.mean_mul, p.mul_mean, m] at hgap
  unfold gap
  linarith only [hgap]

theorem gap_nonneg (p : FiniteLaw Ω) {r : Ω → ℝ} (hr : ∀ i, 0 ≤ r i) :
    0 ≤ gap p r := by
  simpa only [zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using gap_test p hr 0

theorem gap_prod (p : FiniteLaw Ω) (q : FiniteLaw Γ) (r : Ω × Γ → ℝ) :
    gap (p.prod q) r =
      p.mean (fun i => gap q (fun k => r (i,k))) + gap p (fun i => q.mean (fun k => r (i,k))) := by
  simp only [gap, p.mean_prod, p.mean_sub]
  ring

theorem abs_mean_le_lone (p q : FiniteLaw Ω) {f : Ω → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    |p.mean f - q.mean f| ≤ B * p.lone q := by
  rw [FiniteLaw.mean, FiniteLaw.mean, ← sum_sub_distrib, FiniteLaw.lone, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)

theorem transport_prod (p : FiniteLaw Ω) (q : FiniteLaw Γ) (A : Ω × Γ → T) :
    (p.prod q).transport A =
      p.mixture (fun i => q.transport (fun k => A (i,k))) := by
  have he : ∀ u v : FiniteLaw T, u.wt = v.wt → u = v := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    congr
  apply he
  funext x
  rw [FiniteLaw.wt_transport, FiniteLaw.mean_prod, FiniteLaw.wt_mixture]
  rfl

theorem record_test (p : FiniteLaw Ω) (q : FiniteLaw Γ) (A : Ω × Γ → T)
    {f : T → ℝ} {B a : ℝ} (ha : 0 ≤ a) (hf : ∀ x, |f x| ≤ B) :
    p.mean (fun i => (q.transport (fun k => A (i,k))).entropy) +
        a * p.mean (fun i => |q.mean (fun k => f (A (i,k))) -
          (p.prod q).mean (fun w => f (A w))|) ≤
      ((p.prod q).transport A).entropy + (a * B)^2 := by
  let Z := fun i => q.transport (fun k => A (i,k))
  have h := p.entropy_mixture_gain Z (a * B)
  rw [transport_prod]
  apply le_trans _ h
  apply add_le_add le_rfl
  rw [mul_assoc, ← p.mul_mean B]
  apply mul_le_mul_of_nonneg_left _ ha
  apply p.mean_mono
  intro i
  have he := abs_mean_le_lone (Z i) ((p.prod q).transport A) hf
  rw [show Z i = q.transport (fun k => A (i,k)) from rfl,
    FiniteLaw.mean_transport, FiniteLaw.mean_transport, transport_prod] at he
  exact he

theorem gap_bound (p : FiniteLaw Ω) {r : Ω → ℝ} {n : ℝ}
    (hn : 0 < n) (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, r i ≤ n) :
    gap p r ≤ 2 * log n * p.mean r + 1 / n := by
  have hm := p.mean_nonneg hr
  have hg := FiniteLaw.abs_log_test hm (one_div_pos.mpr hn).le
    (fun _ => one_div_pos.mpr hn) 0
  rw [one_div, Real.log_inv] at hg
  have h (i : Ω) : r i * log (r i) ≤ r i * log n := by
    rcases (hr i).eq_or_lt with he | hi
    · rw [← he, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hi (hu i)) hi.le
  have ht := p.mean_mono h
  rw [p.mean_mul] at ht
  rw [gap, one_div]
  linarith only [hg, hm, ht]

end Cerny.Rowan
