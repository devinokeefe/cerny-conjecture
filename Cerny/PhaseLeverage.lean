module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# B.2. Uniform estimates from finite-dimensional leverage

For a family of real-valued functions in a d-dimensional space, evaluation at
index i has squared norm at most ℓ i with ∑ ℓ ≤ d. This controls simultaneous
selection of a different translation for each column. It avoids any choice
of a probability law on translations.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset Module

variable {I J : Type*} [Fintype I] [Fintype J]

omit [Fintype I] in
lemma coordinate_sum {T : Type*} [Fintype T] (v : T → EuclideanSpace ℝ I) (i : I) :
    (∑ t, v t) i = ∑ t, v t i := by
  let e : EuclideanSpace ℝ I →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : I => ℝ) i
  exact map_sum e v univ

/-- B.2.10. Leverage scores for a subspace of real sample functions.
The proof expands in an arbitrary orthonormal basis of that subspace. -/
theorem leverage_subspace (U : Submodule ℝ (EuclideanSpace ℝ I)) :
    ∃ ℓ : I → ℝ, (∀ i, 0 ≤ ℓ i) ∧ ∑ i, ℓ i = finrank ℝ U ∧
      ∀ x : U, ∀ i : I, (x.val i) ^ 2 ≤ ℓ i * ∑ a, (x.val a) ^ 2 := by
  let e := stdOrthonormalBasis ℝ U
  let ℓ (i : I) := ∑ j, ((e j).val i) ^ 2
  refine ⟨ℓ, fun _ => sum_nonneg fun _ _ => sq_nonneg _, ?_, ?_⟩
  · unfold ℓ
    rw [sum_comm]
    have h (j : Fin (finrank ℝ U)) : ∑ i, ((e j).val i) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      change ‖e j‖ ^ 2 = 1
      rw [e.norm_eq_one, one_pow]
    simp [h]
  · intro x i
    have hx : x.val i = ∑ j, (e j).val i * e.repr x j := by
      have h := congrArg (fun u : U => u.val i) (e.sum_repr x)
      simp only [Submodule.coe_sum, coordinate_sum, Submodule.coe_smul_of_tower,
        PiLp.smul_apply, smul_eq_mul] at h
      simp only [mul_comm] at h
      exact h.symm
    have hn : ∑ j, (e.repr x j) ^ 2 = ∑ a, (x.val a) ^ 2 := by
      rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
        LinearIsometryEquiv.norm_map]
      rfl
    calc
      _ = (∑ j, (e j).val i * e.repr x j) ^ 2 := congrArg (fun t : ℝ => t ^ 2) hx
      _ ≤ ℓ i * ∑ j, (e.repr x j) ^ 2 :=
        sum_mul_sq_le_sq_mul_sq univ (fun j => (e j).val i) (fun j => e.repr x j)
      _ = _ := by rw [hn]

/-- B.2.11. One leverage vector works for all choices of coefficients. -/
theorem leverage (v : J → I → ℝ) :
    ∃ ℓ : I → ℝ, (∀ i, 0 ≤ ℓ i) ∧ ∑ i, ℓ i ≤ Fintype.card J ∧
      ∀ c : J → ℝ, ∀ i : I, (∑ j, c j * v j i) ^ 2 ≤
        ℓ i * ∑ a, (∑ j, c j * v j a) ^ 2 := by
  let y (j : J) : EuclideanSpace ℝ I := WithLp.toLp 2 (v j)
  let U := Submodule.span ℝ (Set.range y)
  obtain ⟨ℓ, hℓ, hs, he⟩ := leverage_subspace U
  have hdim : finrank ℝ U ≤ Fintype.card J := finrank_range_le_card (R := ℝ) y
  refine ⟨ℓ, hℓ, hs.trans_le (by exact_mod_cast hdim), ?_⟩
  intro c i
  have hmem : ∑ j, c j • y j ∈ U := by
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  simpa only [coordinate_sum, PiLp.smul_apply, smul_eq_mul, y, PiLp.toLp_apply]
    using he ⟨_, hmem⟩ i

/-- B.2.12. The same bound with arbitrary nonnegative weights.
The index i can subsequently choose its own coefficient vector c. -/
theorem weighted_leverage (v : J → I → ℝ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ ℓ : I → ℝ, (∀ i, 0 ≤ ℓ i) ∧ ∑ i, ℓ i ≤ Fintype.card J ∧
      ∀ c : J → ℝ, ∀ i : I, p i * (∑ j, c j * v j i) ^ 2 ≤
        ℓ i * ∑ a, p a * (∑ j, c j * v j a) ^ 2 := by
  obtain ⟨ℓ, hℓ, hs, he⟩ := leverage (fun j i => v j i * Real.sqrt (p i))
  refine ⟨ℓ, hℓ, hs, ?_⟩
  intro c i
  have h (a : I) :
      (∑ j, c j * (v j a * Real.sqrt (p a))) ^ 2 = p a * (∑ j, c j * v j a) ^ 2 := by
    simp_rw [← mul_assoc, ← sum_mul, mul_pow, Real.sq_sqrt (hp a)]
    exact mul_comm _ _
  simpa only [h] using he c i

end Cerny.Phase
