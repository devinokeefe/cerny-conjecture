module

public import Cerny.RecordsObservation
public import Cerny.RecordsCalibration

/-!
# S2. Occupancy after an independent output law

Averaging the raw counts first costs only the expected number of
repeated outputs. This applies to arbitrary random input sets,
including those with varying cardinality.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Chart Cerny.Stat

universe u

variable {n : ℕ} {ι : Type u} {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
    (A : DFA ι (Fin n)) (t : FiniteLaw Ω) (T : Ω → Finset (Fin n))
    (e : FiniteLaw Λ) (V : Λ → List ι)

theorem occupancy_le_raw (a : FiniteLaw (Fin n))
    (ha : ∀ f : Fin n → ℝ, mass t T * a.mean f = t.mean (fun i => ∑ y ∈ T i, f y))
    (x : Fin n) :
    occupancy (t.prod e) (fun i => A.act (T i.1) (V i.2)) x ≤
      mass t T * (A.wordLaw e V a).wt x := by
  unfold occupancy FiniteLaw.prob
  rw [t.mean_prod, t.mean_comm, DFA.wt_wordLaw, ← e.mul_mean]
  apply e.mean_mono
  intro j
  rw [ha]
  apply t.mean_mono
  intro i
  rw [← counts_apply]
  by_cases hx : x ∈ A.act (T i) (V j)
  · simpa [flag, hx] using one_le_counts hx
  · simpa [flag, hx] using counts_nonneg A (T i) (V j) x

theorem occupancy_error {ε : ℝ} (hm : Mixer A e V ε) (U : Finset (Fin n)) (hu : U.Nonempty) :
    ∑ x, |occupancy (t.prod e) (fun i => A.act (T i.1) (V i.2)) x -
      mass t T / U.card * meanCounts A U e V x| ≤
      mass t T - mass (t.prod e) (fun i => A.act (T i.1) (V i.2)) + mass t T * ε := by
  obtain ⟨a, ha⟩ := origin_row t T A.start
  let R := fun i : Ω × Λ => A.act (T i.1) (V i.2)
  let μ := A.wordLaw e V a
  let ν := A.wordLaw e V (FiniteLaw.uniformOn U hu)
  have hμ : μ.lone ν ≤ ε := hm.inputs _ _
  have hp := mass_nonneg t T
  have hu' : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hu)).ne'
  have hstep (x : Fin n) :
      |occupancy (t.prod e) R x - mass t T / U.card * meanCounts A U e V x| ≤
        mass t T * μ.wt x - occupancy (t.prod e) R x + mass t T * |μ.wt x - ν.wt x| := by
    rw [meanCounts_eq A hu, ← mul_assoc, div_mul_cancel₀ _ hu']
    have hle : occupancy (t.prod e) R x ≤ mass t T * μ.wt x :=
      occupancy_le_raw A t T e V a ha x
    have h := abs_sub_le (occupancy (t.prod e) R x) (mass t T * μ.wt x) (mass t T * ν.wt x)
    rw [abs_sub_comm (occupancy (t.prod e) R x) (mass t T * μ.wt x), abs_of_nonneg (sub_nonneg.mpr hle), ← mul_sub, abs_mul, abs_of_nonneg hp] at h
    exact h
  apply (Finset.sum_le_sum (fun x _ => hstep x)).trans
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    μ.sum_eq_one, mul_one, occupancy_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hμ hp)

theorem mass_tiny (hn : 1 ≤ (n : ℝ)) :
    mass t T * (n : ℝ)^(-12:ℝ) ≤ 1 := by
  have hb : mass t T ≤ n := t.mean_le fun i => Nat.cast_le.mpr
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (n : ℝ)^(-12:ℝ))).trans
  rw [Real.rpow_neg (zero_lt_one.trans_le hn).le, ← div_eq_mul_inv,
    div_le_one (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _)]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1 : ℝ) ≤ 12)

theorem output_prob {ε : ℝ} (hm : Mixer A e V ε) (U : Finset (Fin n)) (hu : U.Nonempty)
    (x y : Fin n) :
    e.prob (fun i => A.evalFrom x (V i) = y) ≤ meanCounts A U e V y / U.card + ε := by
  have hu' : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hu)).ne'
  rw [meanCounts_eq A hu, mul_div_cancel_left₀ _ hu']
  change (outputLaw A e V x).wt y ≤ _
  have h := (le_abs_self _).trans
    (((outputLaw A e V x).abs_wt_sub_le_lone _ y).trans
      (hm.input x (FiniteLaw.uniformOn U hu)))
  linarith only [h]

end Cerny.Scale
