module

public import Cerny.PhaseDiffuseProbe

/-!
# G9. Sampling a common separating transcript
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset

variable {Ω I : Type*} [Fintype Ω]

theorem copies (p : FiniteLaw Ω) (N : ℕ) :
    ∃ q : FiniteLaw (Fin N → Ω),
      (∀ f : Ω → ℝ, q.mean (fun z => ∑ i, f (z i)) = N * p.mean f) ∧
      ∀ P : Ω → Prop, q.prob (fun z => ∀ i, P (z i)) = (p.prob P)^N := by
  classical
  induction N with
  | zero =>
    refine ⟨FiniteLaw.point Fin.elim0, ?_, ?_⟩
    · intro f; simp
    intro P
    simp [FiniteLaw.prob]
  | succ N ih =>
    obtain ⟨q, hq, hp⟩ := ih
    let U := fun z : Ω × (Fin N → Ω) => Fin.cons (α := fun _ : Fin (N+1) => Ω) z.1 z.2
    refine ⟨(p.prod q).transport U, ?_, ?_⟩
    · intro f
      rw [FiniteLaw.mean_transport, FiniteLaw.mean_prod]
      simp only [Fin.sum_univ_succ, U, Fin.cons_zero, Fin.cons_succ, FiniteLaw.mean_add,
        FiniteLaw.mean_const, hq, Nat.cast_succ]
      ring
    intro P
    have h (x : Ω) (z : Fin N → Ω) : flag (∀ i, P (U (x,z) i)) =
        flag (P x) * flag (∀ i, P (z i)) := by
      by_cases hx : P x <;> simp [U, Fin.forall_fin_succ, hx]
    rw [FiniteLaw.prob, FiniteLaw.mean_transport, FiniteLaw.mean_prod]
    simp only [h, q.mul_mean, p.mean_mul]
    exact (congrArg (fun b => p.prob P * b) (hp P)).trans (pow_succ' _ _).symm

theorem sample (p : FiniteLaw Ω) (X : Finset I) (P : I → Ω → Prop)
    (N : ℕ) (f : Ω → ℝ) {t B : ℝ} (hf : ∀ w, 0 ≤ f w)
    (hp : ∀ i ∈ X, t ≤ p.prob (P i))
    (hb : (X.card : ℝ) * Real.exp (-(N:ℝ) * t) ≤ 1/2)
    (he : (N:ℝ) * p.mean f < B/2) :
    ∃ z : Fin N → Ω, (∀ i ∈ X, ∃ j, P i (z j)) ∧ ∑ j, f (z j) < B := by
  classical
  obtain ⟨q, hq, h⟩ := copies p N
  let R := fun i (z : Fin N → Ω) => ∀ j, ¬ P i (z j)
  have hsmall (i : I) (hi : i ∈ X) : q.prob (R i) ≤ Real.exp (-(N:ℝ) * t) := by
    have ht : p.prob (fun w => ¬P i w) ≤ Real.exp (-t) := by
      rw [FiniteLaw.prob_not]
      linarith only [hp _ hi, Real.add_one_le_exp (-t)]
    unfold R
    rw [h (fun w => ¬P i w), neg_mul, ← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (p.prob_nonneg _) ht N
  have hw := (q.prob_exists_le_sum X R).trans (sum_le_sum hsmall)
  rw [sum_const, nsmul_eq_mul] at hw
  let W := fun z => ¬ ∃ i ∈ X, R i z
  have hW : 1/2 ≤ q.prob W := by
    unfold W
    rw [FiniteLaw.prob_not]
    linarith only [hw, hb]
  have hB : 0 < B := by
    have : 0 ≤ (N:ℝ) * p.mean f := mul_nonneg (Nat.cast_nonneg _) (p.mean_nonneg hf)
    linarith
  have hsel : q.mean (fun z => ∑ j, f (z j)) < q.prob W * B := by
    rw [hq]
    linarith only [he, mul_le_mul_of_nonneg_right hW hB.le]
  obtain ⟨z, hz, hc⟩ := q.exists_good_of_mean_lt (fun z => sum_nonneg fun _ _ => hf _) hsel
  refine ⟨z, ?_, hc⟩
  intro i hi
  by_contra! hbad
  exact hz ⟨i, hi, hbad⟩

end Cerny.Diffuse
