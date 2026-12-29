module

public import Cerny.RecordsLaw
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Case B, Part 6.1. Mixing and finite laws

Distances are full ℓ¹ distances, twice the usual total variation.
Products of two mixers multiply the stated bounds. Prepending or
appending any independent word law cannot worsen the bound.
-/

@[expose] public section

noncomputable section

namespace Cerny

variable {σ τ Ω Λ : Type*} [Fintype σ] [Fintype τ] [Fintype Ω] [Fintype Λ]

namespace FiniteLaw

def lone (d e : FiniteLaw σ) : ℝ := ∑ x, |d.wt x - e.wt x|

theorem lone_nonneg (d e : FiniteLaw σ) : 0 ≤ d.lone e :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem lone_comm (d e : FiniteLaw σ) : d.lone e = e.lone d :=
  Finset.sum_congr rfl (fun _ _ => abs_sub_comm _ _)

theorem lone_triangle (d e f : FiniteLaw σ) : d.lone f ≤ d.lone e + e.lone f := by
  rw [lone, lone, lone, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => abs_sub_le _ _ _)

theorem abs_wt_sub_le_lone (d e : FiniteLaw σ) (x : σ) :
    |d.wt x - e.wt x| ≤ d.lone e :=
  Finset.single_le_sum (f := fun x => |d.wt x - e.wt x|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-- Averaging both laws with the same coefficients. -/
theorem lone_mixture_shared (d : FiniteLaw Ω) (P Q : Ω → FiniteLaw σ) :
    (d.mixture P).lone (d.mixture Q) ≤ d.mean (fun i => (P i).lone (Q i)) := by
  simp only [lone, wt_mixture, mean_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [← mean_sub]
  exact d.abs_mean_le _

theorem lone_mixture_right (d : FiniteLaw Ω) (p : FiniteLaw σ) (Q : Ω → FiniteLaw σ) :
    p.lone (d.mixture Q) ≤ d.mean (fun i => p.lone (Q i)) := by
  simpa only [lone, wt_mixture, mean_const] using d.lone_mixture_shared (fun _ => p) Q

/-- Center the transition kernel at an arbitrary fixed row. -/
theorem lone_mixture_center (d e : FiniteLaw σ) (P : σ → FiniteLaw τ) (b : τ → ℝ)
    {δ : ℝ} (hP : ∀ i, ∑ j, |(P i).wt j - b j| ≤ δ) :
    (d.mixture P).lone (e.mixture P) ≤ d.lone e * δ := by
  have hz : ∑ i, (d.wt i - e.wt i) = 0 := by
    rw [Finset.sum_sub_distrib, d.sum_eq_one, e.sum_eq_one, sub_self]
  have he (j : τ) : (d.mixture P).wt j - (e.mixture P).wt j =
      ∑ i, (d.wt i - e.wt i) * ((P i).wt j - b j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]
    simp only [wt_mixture, mean, sub_mul, Finset.sum_sub_distrib]
  unfold lone
  simp_rw [he]
  apply (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)).trans
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simp only [abs_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hP i) (abs_nonneg _)

theorem lone_mixture_contract (d e : FiniteLaw σ) (P : σ → FiniteLaw τ) :
    (d.mixture P).lone (e.mixture P) ≤ d.lone e := by
  have h := d.lone_mixture_center e P (fun _ => 0) (δ := 1) (by
    intro i
    simp only [sub_zero, fun j => abs_of_nonneg ((P i).nonneg j), (P i).sum_eq_one, le_refl])
  rwa [mul_one] at h

theorem lone_transport (d e : FiniteLaw σ) (f : σ → τ) :
    (d.transport f).lone (e.transport f) ≤ d.lone e :=
  d.lone_mixture_contract e (fun i => point (f i))

end FiniteLaw

variable {α : Type*}

/-- Output distribution of the finite law of words, from one input. -/
def outputLaw (A : DFA α σ) (d : FiniteLaw Ω) (W : Ω → List α) (x : σ) : FiniteLaw σ :=
  d.transport (fun i => A.evalFrom x (W i))

def Mixer (A : DFA α σ) (d : FiniteLaw Ω) (W : Ω → List α) (δ : ℝ) : Prop :=
  ∀ x y : σ, (outputLaw A d W x).lone (outputLaw A d W y) ≤ δ

theorem FiniteLaw.eq_of_wt_eq {d e : FiniteLaw σ} (h : d.wt = e.wt) : d = e := by
  cases d
  cases e
  congr

theorem outputLaw_append (A : DFA α σ) (d : FiniteLaw Ω) (W : Ω → List α)
    (e : FiniteLaw Λ) (V : Λ → List α) (x : σ) :
    outputLaw A (d.prod e) (fun i => W i.1 ++ V i.2) x =
      (outputLaw A d W x).mixture (outputLaw A e V) := by
  have he : (outputLaw A (d.prod e) (fun i => W i.1 ++ V i.2) x).wt =
      ((outputLaw A d W x).mixture (outputLaw A e V)).wt := by
    funext y
    simp only [outputLaw, FiniteLaw.wt_transport, FiniteLaw.mean_prod,
      DFA.evalFrom_of_append, FiniteLaw.wt_mixture, FiniteLaw.mean_transport]
  exact FiniteLaw.eq_of_wt_eq he

namespace Mixer

variable {A : DFA α σ} {d : FiniteLaw Ω} {W : Ω → List α}
    {e : FiniteLaw Λ} {V : Λ → List α} {δ ε : ℝ}

theorem mono (h : Mixer A d W δ) (he : δ ≤ ε) : Mixer A d W ε :=
  fun x y => (h x y).trans he

theorem one_to_law (h : Mixer A d W δ) (x : σ) (b : FiniteLaw σ) :
    (outputLaw A d W x).lone (b.mixture (outputLaw A d W)) ≤ δ :=
  (b.lone_mixture_right _ _).trans (b.mean_le (h x))

theorem law_to_law (h : Mixer A d W δ) (a b : FiniteLaw σ) :
    (a.mixture (outputLaw A d W)).lone (b.mixture (outputLaw A d W)) ≤ δ := by
  rw [FiniteLaw.lone_comm]
  exact (a.lone_mixture_right _ _).trans (a.mean_le fun i =>
    (FiniteLaw.lone_comm _ _).trans_le (h.one_to_law i b))

theorem append (h : Mixer A d W δ) (e : FiniteLaw Λ) (V : Λ → List α) :
    Mixer A (d.prod e) (fun i => W i.1 ++ V i.2) δ := by
  intro x y
  rw [outputLaw_append, outputLaw_append]
  exact (FiniteLaw.lone_mixture_contract _ _ _).trans (h x y)

theorem prepend (h : Mixer A e V δ) (d : FiniteLaw Ω) (W : Ω → List α) :
    Mixer A (d.prod e) (fun i => W i.1 ++ V i.2) δ := by
  intro x y
  rw [outputLaw_append, outputLaw_append]
  exact h.law_to_law _ _

theorem prod (h : Mixer A d W δ) (h' : Mixer A e V ε) :
    Mixer A (d.prod e) (fun i => W i.1 ++ V i.2) (δ * ε) := by
  intro x y
  rw [outputLaw_append, outputLaw_append]
  have he := (FiniteLaw.lone_nonneg _ _).trans (h' x y)
  exact (FiniteLaw.lone_mixture_center _ _ _ (outputLaw A e V x).wt
    (fun i => h' i x)).trans (mul_le_mul_of_nonneg_right (h x y) he)

end Mixer

end Cerny
