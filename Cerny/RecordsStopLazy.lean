module

public import Cerny.ChartInsertion

/-!
# Subquadratic mixing. Lazy insertion with a public suffix

The same linear entropy inequality is averaged over a displayed
suffix, chosen independently of all the earlier words.
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open FiniteLaw

variable {σ Ω Λ : Type*} [Fintype σ] [Fintype Ω] [Fintype Λ]

theorem lazy_drift (d : FiniteLaw Ω) (p : FiniteLaw σ) (P : Ω → FiniteLaw σ)
    (a : ℝ) (ha : 0 ≤ a) :
    p.entropy + d.mean (fun i => (P i).entropy) + a * d.mean (fun i => p.lone (P i))
      ≤ 2 * ((fairCoin.prod d).mixture (coinChoice p P)).entropy + 2 * a^2 := by
  let b := fairCoin.prod d
  let Q := coinChoice p P
  let m := b.mixture Q
  have htri (i : Ω) : p.lone (P i) ≤ (P i).lone m + p.lone m := by
    rw [add_comm, (P i).lone_comm m]
    exact p.lone_triangle m (P i)
  have hm := d.mean_mono htri
  rw [mean_add,mean_const] at hm
  have hl : d.mean (fun i => p.lone (P i)) ≤ 2 * b.mean (fun i => (Q i).lone m) := by
    simp only [b, Q, coinChoice, mean_prod, mean_fairCoin, ite_true,
      Bool.false_eq_true, ite_false, mean_const]
    linarith only [hm]
  have he : p.entropy + d.mean (fun i => (P i).entropy) =
      2 * b.mean (fun i => (Q i).entropy) := by
    simp only [b,Q,coinChoice,mean_prod,mean_fairCoin,ite_true,Bool.false_eq_true,
      ite_false,mean_const]
    ring
  rw [he]
  change _ ≤ 2 * m.entropy + 2 * a^2
  have hg := b.entropy_mixture_gain Q a
  change _ + a*b.mean (fun i => (Q i).lone m) ≤ m.entropy + a^2 at hg
  linarith only [hg,mul_le_mul_of_nonneg_left hl ha]

theorem lazy_gain (e : FiniteLaw Λ) (d : FiniteLaw Ω) (p : Λ → FiniteLaw σ)
    (P : Λ → Ω → FiniteLaw σ) {H ε : ℝ} (hε : 0 ≤ ε)
    (hp : H ≤ e.mean fun v => (p v).entropy)
    (hP : ∀ i, H ≤ e.mean fun v => (P v i).entropy)
    (hgap : ε ≤ d.mean fun i => e.mean fun v => (p v).lone (P v i)) :
    H + ε^2/16 ≤ e.mean fun v =>
      ((fairCoin.prod d).mixture (coinChoice (p v) (P v))).entropy := by
  have h := e.mean_mono (fun v => lazy_drift d (p v) (P v) (ε/4) (by positivity))
  rw [mean_add,mean_add,mul_mean,mean_add,mul_mean,mean_const,
    e.mean_comm d (fun v i => (P v i).entropy),
    e.mean_comm d (fun v i => (p v).lone (P v i))] at h
  linarith only [hp,d.le_mean hP,mul_le_mul_of_nonneg_left hgap hε,h]

end Cerny.Short
