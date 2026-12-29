module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finite probability estimates

Expectations are finite real sums. The selection lemma fixes one draw
before the next independent command is revealed.
-/

@[expose] public section

noncomputable section

namespace Cerny

open scoped Classical in
/-- A real-valued flag for an event. -/
def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem flag_of_true {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]
@[simp] theorem flag_of_false {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag, h]

theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> simp
theorem flag_le_one (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> simp

theorem flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hP : P
  · rw [flag_of_true hP, flag_of_true (h hP)]
  · rw [flag_of_false hP]
    exact flag_nonneg _

/-- A probability distribution on a finite sample type. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  wt : Ω → ℝ
  nonneg : ∀ i, 0 ≤ wt i
  sum_eq_one : ∑ i, wt i = 1

namespace FiniteLaw

variable {Ω Ω' ι : Type*} [Fintype Ω] [Fintype Ω'] (d : FiniteLaw Ω)

def mean (f : Ω → ℝ) : ℝ := ∑ i, d.wt i * f i

def prob (P : Ω → Prop) : ℝ := d.mean fun i => flag (P i)

@[simp] theorem mean_const (a : ℝ) : d.mean (fun _ => a) = a := by
  rw [mean, ← Finset.sum_mul, d.sum_eq_one, one_mul]

theorem mean_mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : d.mean f ≤ d.mean g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (d.nonneg i)

theorem mean_nonneg {f : Ω → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ d.mean f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (d.nonneg i) (h i)

theorem mean_le {f : Ω → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : d.mean f ≤ a :=
  (d.mean_mono (g := fun _ => a) h).trans_eq (d.mean_const _)

theorem le_mean {f : Ω → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ d.mean f :=
  (d.mean_const _).symm.trans_le (d.mean_mono (f := fun _ => a) h)

theorem mean_add (f g : Ω → ℝ) :
    d.mean (fun i => f i + g i) = d.mean f + d.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (f g : Ω → ℝ) :
    d.mean (fun i => f i - g i) = d.mean f - d.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_mul (f : Ω → ℝ) (c : ℝ) :
    d.mean (fun i => f i * c) = d.mean f * c := by
  simp only [mean, Finset.sum_mul, mul_assoc]

theorem mul_mean (c : ℝ) (f : Ω → ℝ) :
    d.mean (fun i => c * f i) = c * d.mean f := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mean_sum (s : Finset ι) (f : ι → Ω → ℝ) :
    d.mean (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, d.mean (f j) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem abs_mean_le (f : Ω → ℝ) : |d.mean f| ≤ d.mean (fun i => |f i|) := by
  unfold mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul, abs_of_nonneg (d.nonneg i)]

def prod (e : FiniteLaw Ω') : FiniteLaw (Ω × Ω') where
  wt x := d.wt x.1 * e.wt x.2
  nonneg x := mul_nonneg (d.nonneg _) (e.nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, e.sum_eq_one, d.sum_eq_one]

@[simp] theorem wt_prod (e : FiniteLaw Ω') (x : Ω × Ω') :
    (d.prod e).wt x = d.wt x.1 * e.wt x.2 := rfl

theorem mean_prod (e : FiniteLaw Ω') (f : Ω × Ω' → ℝ) :
    (d.prod e).mean f = d.mean fun i => e.mean fun j => f (i, j) := by
  simp only [mean, Fintype.sum_prod_type, wt_prod, mul_assoc, Finset.mul_sum]

theorem mean_comm (e : FiniteLaw Ω') (f : Ω → Ω' → ℝ) :
    (d.mean fun i => e.mean fun j => f i j) =
      e.mean fun j => d.mean fun i => f i j := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem prob_nonneg (P : Ω → Prop) : 0 ≤ d.prob P :=
  d.mean_nonneg fun _ => flag_nonneg _

theorem prob_le_one (P : Ω → Prop) : d.prob P ≤ 1 :=
  d.mean_le fun _ => flag_le_one _

theorem prob_mono {P Q : Ω → Prop} (h : ∀ i, P i → Q i) :
    d.prob P ≤ d.prob Q := d.mean_mono fun i => flag_mono (h i)

theorem prob_not (P : Ω → Prop) :
    d.prob (fun i => ¬ P i) = 1 - d.prob P := by
  have h : (fun i => flag (¬ P i)) = fun i => 1 - flag (P i) := by
    funext i
    by_cases h : P i <;> simp [flag, h]
  rw [prob, h, mean_sub, mean_const, prob]

theorem prob_or_le (P Q : Ω → Prop) :
    d.prob (fun i => P i ∨ Q i) ≤ d.prob P + d.prob Q := by
  unfold prob
  rw [← mean_add]
  apply d.mean_mono
  intro i
  by_cases h : P i <;> by_cases k : Q i <;> simp [flag, h, k]

theorem prob_exists_le_sum (s : Finset ι) (P : ι → Ω → Prop) :
    d.prob (fun i => ∃ x ∈ s, P x i) ≤ ∑ x ∈ s, d.prob (P x) := by
  unfold prob
  rw [← mean_sum]
  apply d.mean_mono
  intro i
  by_cases h : ∃ x ∈ s, P x i
  · rw [flag_of_true h]
    obtain ⟨x, hx, hP⟩ := h
    have hle := Finset.single_le_sum (f := fun z => flag (P z i))
      (fun _ _ => flag_nonneg _) hx
    rwa [flag_of_true hP] at hle
  · rw [flag_of_false h]
    exact Finset.sum_nonneg fun _ _ => flag_nonneg _

include d in
/-- A finite law always admits some sample. No positivity of every weight is assumed. -/
theorem exists_sample : Nonempty Ω := by
  by_contra h
  have hs : ∑ i, d.wt i = 0 := Finset.sum_eq_zero fun i _ => (h ⟨i⟩).elim
  exact one_ne_zero (d.sum_eq_one.symm.trans hs)

/-- A sample below the average of any real-valued observable. -/
theorem exists_le_mean (f : Ω → ℝ) : ∃ i, f i ≤ d.mean f := by
  obtain ⟨i⟩ := d.exists_sample
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ f ⟨i, Finset.mem_univ i⟩
  exact ⟨j, d.le_mean (fun k => hj k (Finset.mem_univ k))⟩

/-- Fix one good sample with a low conditional cost. -/
theorem exists_good_of_mean_lt {P : Ω → Prop} {f : Ω → ℝ} {ε : ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : d.mean f < d.prob P * ε) :
    ∃ i, P i ∧ f i < ε := by
  by_contra hn
  apply (not_le_of_gt h)
  rw [prob, ← mean_mul]
  apply d.mean_mono
  intro i
  by_cases hi : P i
  · rw [flag_of_true hi, one_mul]
    exact le_of_not_gt fun hlt => hn ⟨i, hi, hlt⟩
  · rw [flag_of_false hi, zero_mul]
    exact hf i

/-- A uniform bound outside one exceptional event with bounded loss on it. -/
theorem abs_mean_sub_le {f g : Ω → ℝ} {a b : ℝ} {P : Ω → Prop}
    (h : ∀ i, |f i - g i| ≤ a + b * flag (P i)) :
    |d.mean f - d.mean g| ≤ a + b * d.prob P := by
  rw [← mean_sub]
  refine (d.abs_mean_le _).trans ((d.mean_mono h).trans_eq ?_)
  rw [mean_add, mean_const, mul_mean, prob]

theorem abs_mean_sub_le_of_good {f g : Ω → ℝ} {a b : ℝ} {P : Ω → Prop}
    (ha : 0 ≤ a) (hgood : ∀ i, ¬P i → |f i - g i| ≤ a)
    (hbad : ∀ i, P i → |f i - g i| ≤ b) :
    |d.mean f - d.mean g| ≤ a + b * d.prob P := by
  apply d.abs_mean_sub_le
  intro i
  by_cases hi : P i
  · rw [flag_of_true hi, mul_one]
    exact (hbad i hi).trans (le_add_of_nonneg_left ha)
  · rw [flag_of_false hi, mul_zero, add_zero]
    exact hgood i hi

end FiniteLaw

end Cerny

