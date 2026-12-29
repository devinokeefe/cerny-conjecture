module

public import Cerny.RecordsOccupancy
public import Cerny.RecordsDrift

/-!
# S2. Calibration by two independent executions

For a fixed second execution, the raw count from the first execution
through the mixer is close to the translated reference row. Averaging
over the second execution charges precisely twice the rank loss and
a single mixing error.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Chart Cerny.Stat

universe u

variable {n : ℕ} {ι : Type u} {Ω Λ : Type}
    [Fintype Ω] [Fintype Λ] {A : DFA ι (Fin n)}
    {B : List ι} {t : FiniteLaw Ω} {T : Ω → Finset (Fin n)}
    {e : FiniteLaw Λ} {V : Λ → List ι} {ε : ℝ}

theorem mean_raw (A : DFA ι (Fin n)) (t : FiniteLaw Ω) (T : Ω → Finset (Fin n))
    (e : FiniteLaw Λ) (V : Λ → List ι)
    (a : FiniteLaw (Fin n))
    (ha : ∀ f : Fin n → ℝ, mass t T * a.mean f = t.mean (fun i => ∑ y ∈ T i, f y))
    (x : Fin n) :
    mass t T * (A.wordLaw e V a).wt x =
      (t.prod e).mean (fun i => counts A (T i.1) (V i.2) x) := by
  rw [t.mean_prod, t.mean_comm, DFA.wt_wordLaw, ← e.mul_mean]
  apply congrArg e.mean
  funext j
  rw [ha]
  simp only [counts_apply]

theorem mean_raw_close (hm : Mixer A e V ε)
    (U : Finset (Fin n)) (hu : U.Nonempty) :
    ∑ x, |mass t T / U.card * meanCounts A U e V x -
      (t.prod e).mean (fun i => counts A (T i.1) (V i.2) x)| ≤ mass t T * ε := by
  obtain ⟨a, ha⟩ := origin_row t T A.start
  have h := hm.inputs (FiniteLaw.uniformOn U hu) a
  have hp := mass_nonneg t T
  have hu' : (U.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hu)).ne'
  simp_rw [← mean_raw A t T e V a ha, meanCounts_eq A hu]
  simp only [← mul_assoc, div_mul_cancel₀ _ hu', ← mul_sub, abs_mul, abs_of_nonneg hp,
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h hp

theorem mean_raw_defect (Y : Finset (Fin n))
    (hy : ∀ i k, A.act (T i) (V k) ⊆ Y) :
    ∑ x, |(t.prod e).mean (fun i => counts A (T i.1) (V i.2) x) - setRow Y x| ≤
      mass t T + Y.card - 2 * mass (t.prod e) (fun i => A.act (T i.1) (V i.2)) := by
  have hstep (x : Fin n) :
      |(t.prod e).mean (fun i => counts A (T i.1) (V i.2) x) - setRow Y x| ≤
        (t.prod e).mean (fun i => |counts A (T i.1) (V i.2) x - setRow Y x|) := by
    simpa only [FiniteLaw.mean_sub, FiniteLaw.mean_const] using
      (t.prod e).abs_mean_le (fun i => counts A (T i.1) (V i.2) x - setRow Y x)
  apply (Finset.sum_le_sum (fun x _ => hstep x)).trans
  rw [← (t.prod e).mean_sum Finset.univ
    (fun x i => |counts A (T i.1) (V i.2) x - setRow Y x|)]
  have he (i : Ω × Λ) :
      (∑ x, |counts A (T i.1) (V i.2) x - setRow Y x|) =
        ((T i.1).card : ℝ) + Y.card - 2 * (A.act (T i.1) (V i.2)).card :=
    count_error (hy i.1 i.2)
  simp only [he, FiniteLaw.mean_sub, FiniteLaw.mean_add, FiniteLaw.mean_const, FiniteLaw.mul_mean,
    mass, FiniteLaw.mean_prod, le_refl]

theorem mean_calibration (hm : Mixer A e V ε)
    (U : Finset (Fin n)) (hu : U.Nonempty) (Y : Finset (Fin n))
    (hy : ∀ i k, A.act (T i) (V k) ⊆ Y) :
    ∑ x, |mass t T / U.card * meanCounts A U e V x - setRow Y x| ≤
      mass t T * ε + (mass t T + Y.card -
        2 * mass (t.prod e) (fun i => A.act (T i.1) (V i.2))) := by
  have h := mean_raw_close (t := t) (T := T) hm U hu
  have h' := mean_raw_defect (t := t) (e := e) Y hy
  apply le_trans _ (add_le_add h h')
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _

end Cerny.Scale
