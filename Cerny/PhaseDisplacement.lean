module

public import Cerny.PhaseStable
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# B.4. Conditional displacement of a transported observable

The observable is any sum of coordinate scores w i (f i). Only a uniform
bound on the sum of their squares is needed, including when the scores
depend on an arbitrary fixed transport before and after the varied map.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Sampling

open Finset Real

variable {Q : Type*} [Fintype Q]

def observable (w : Q → Q → ℝ) (f : Q → Q) : ℝ := ∑ i, w i (f i)

def center (F : Finset (Q → Q)) (w : Q → Q → ℝ) : ℝ :=
  (∑ f ∈ F, observable w f) / F.card

def EnergyBound (F : Finset (Q → Q)) (w : Q → Q → ℝ) (A : ℝ) : Prop :=
  ∀ f ∈ F, ∑ i, w i (f i) ^ 2 ≤ A

lemma sum_count_mul (F : Finset (Q → Q)) (w : Q → Q → ℝ) :
    ∑ e : Q × Q, count F e.1 e.2 * w e.1 e.2 = ∑ f ∈ F, observable w f := by
  rw [Fintype.sum_prod_type]
  simp_rw [count_weighted]
  exact sum_comm

lemma EnergyBound.total {F C : Finset (Q → Q)} {w : Q → Q → ℝ} {A : ℝ}
    (h : EnergyBound F w A) (hC : C ⊆ F) :
    ∑ e : Q × Q, count C e.1 e.2 * w e.1 e.2 ^ 2 ≤ C.card * A := by
  rw [sum_count_mul C (fun i y => w i y ^ 2)]
  simpa [observable] using sum_le_sum (s := C) fun f hf => h f (hC hf)

/-- B.4.19. Weighted Cauchy in count units. -/
theorem compare_weights {T : Type*} [Fintype T] (a b v : T → ℝ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    ((∑ t, a t * v t) - ∑ t, b t * v t) ^ 2 ≤
      (∑ t, hell (a t) (b t)) *
        (2 * ((∑ t, a t * v t ^ 2) + ∑ t, b t * v t ^ 2)) := by
  let u (t : T) := √(a t) - √(b t)
  let z (t : T) := (√(a t) + √(b t)) * v t
  have h₁ (t : T) : a t * v t - b t * v t = u t * z t := by
    unfold u z
    rw [← mul_assoc, mul_comm (_ - _) (_ + _), ← sq_sub_sq,
      Real.sq_sqrt (ha t), Real.sq_sqrt (hb t), sub_mul]
  have h₂ (t : T) : z t ^ 2 ≤ 2 * (a t * v t ^ 2 + b t * v t ^ 2) := by
    unfold z
    rw [mul_pow, ← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith [Real.sq_sqrt (ha t), Real.sq_sqrt (hb t), sq_nonneg (√(a t) - √(b t))]
  rw [← sum_sub_distrib]
  simp_rw [h₁]
  refine (sum_mul_sq_le_sq_mul_sq univ u z).trans (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun t _ => h₂ t

/-- B.4.20. An event of mass p costs at most 1 + log (1/p).
The second moment A is paid only on the observed entries of each map. -/
theorem Stable.displacement {K A : ℝ} {F C : Finset (Q → Q)} {w : Q → Q → ℝ}
    (h : Stable K F) (hK : 0 ≤ K) (hc : C.Nonempty) (hC : C ⊆ F)
    (hw : EnergyBound F w A) (hA : 0 ≤ A) :
    (∑ f ∈ C, (observable w f - center F w)) ^ 2 ≤
      4 * K * A * (1 + log ((F.card : ℝ) / C.card)) * (C.card : ℝ) ^ 2 := by
  have hm : 0 < (F.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hc.mono hC))
  let p := (C.card : ℝ) / F.card
  have hp : 0 ≤ p := by unfold p; positivity
  have hs := compare_weights (T := Q × Q) (fun e => count C e.1 e.2)
    (fun e => p * count F e.1 e.2) (fun e => w e.1 e.2)
    (fun e => count_nonneg _ _ _) (fun e => mul_nonneg hp (count_nonneg _ _ _))
  simp only [mul_assoc p, ← mul_sum, sum_count_mul C w, sum_count_mul F w] at hs
  have h₁ : ∑ e : Q × Q, hell (count C e.1 e.2) (p * count F e.1 e.2) ≤
      K * (C.card * (1 + log ((F.card : ℝ) / C.card))) := by
    rw [Fintype.sum_prod_type]
    exact h.helling hK hc hC
  have h₂ := mul_le_mul_of_nonneg_left (hw.total (Subset.rfl)) hp
  rw [← mul_assoc, show p * F.card = C.card from div_mul_cancel₀ _ hm.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add (hw.total hC) h₂)
    (show (0 : ℝ) ≤ 2 by norm_num)
  have hh := sum_nonneg (s := univ) fun e : Q × Q => fun _ =>
    hell_nonneg (count C e.1 e.2) (p * count F e.1 e.2)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul,
    show (C.card : ℝ) * center F w = p * ∑ f ∈ F, observable w f by
      unfold center p
      ring]
  apply hs.trans
  apply (mul_le_mul_of_nonneg_left h₃ hh).trans
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
  exact le_of_eq (by ring)

end Cerny.Phase.Sampling
