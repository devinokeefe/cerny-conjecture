module

public import Cerny.RecordsCalibration
public import Cerny.PhaseReturnHits
public import Cerny.CodeRows

/-!
# S2. Estimates for one prepend in the random program

All three estimates are uniform in the already exposed suffix.
Only the new mixer is averaged. The counting row has an absolute
increment bound on each realization.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Chart

universe u

variable {n : ℕ} {ι : Type u} {Ω : Type} [Fintype Ω]
    {A : DFA ι (Fin n)} {B : List ι} {p : FiniteLaw Ω} {W : Ω → List ι}
    {H b d d₀ : ℕ} {α δ : ℝ}

theorem count_error {R Y : Finset (Fin n)} {v : List ι}
    (hret : A.act R v ⊆ Y) :
    massAbs (counts A R v - setRow Y) =
      (R.card : ℝ) + Y.card - 2 * (A.act R v).card := by
  have hentry (x : Fin n) : |counts A R v x - setRow Y x| =
      counts A R v x + setRow Y x - 2 * setRow (A.act R v) x := by
    by_cases hx : x ∈ A.act R v
    · rw [setRow, ite_eq_left (hret hx), setRow, ite_eq_left hx,
        abs_of_nonneg (sub_nonneg.mpr (one_le_counts hx))]
      ring
    · by_cases hy : x ∈ Y <;> simp [counts_zero_outside hx, setRow, hx, hy]
  simp only [massAbs, Pi.sub_apply, hentry, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, counts_total, sum_setRow]

theorem push_mean (A : DFA ι (Fin n)) (s : List ι) (p : FiniteLaw Ω)
    (z : Ω → Fin n → ℝ) (x : Fin n) :
    A.pushRow s (fun y => p.mean fun i => z i y) x =
      p.mean (fun i => A.pushRow s (z i) x) := by
  simp only [DFA.pushRow_apply]
  rw [p.mean_sum Finset.univ (fun y i => if A.evalFrom y s = x then z i y else 0)]
  exact Finset.sum_congr rfl fun y _ => by by_cases h : A.evalFrom y s = x <;> simp [h]

theorem push_lone (A : DFA ι (Fin n)) (s : List ι) (a b : Fin n → ℝ) :
    massAbs (A.pushRow s a - A.pushRow s b) ≤ massAbs (a - b) := by
  rw [← map_sub]
  exact massAbs_push_le _ _ _

namespace FullInput

variable (f : FullInput A B H b d d₀ α δ p W)
include f

theorem program_loss (v : List ι) (hret : A.act (A.fullImage B) v ⊆ A.fullImage B)
    (hv : A.rank B - (A.act (A.fullImage B) v).card ≤ d) (i : Ω) :
    massAbs (counts A (A.fullImage B) (v ++ (W i ++ B)) - setRow (A.fullImage B)) ≤
      2 * ((d : ℝ) + d₀) := by
  have hsub : A.act (A.fullImage B) (v ++ (W i ++ B)) ⊆ A.fullImage B :=
    (A.act_subset_fullImage _ _).trans ((A.fullImage_append_subset _ _).trans
      (A.fullImage_append_subset _ _))
  have hpart := A.loss_subset hret (W i ++ B)
  have he := f.early i
  rw [DFA.rank, DFA.rank, DFA.fullImage_append] at he
  rw [DFA.rank] at hv
  rw [count_error hsub, DFA.act_append]
  have hall : (A.fullImage B).card ≤ d + d₀ +
      (A.act (A.act (A.fullImage B) v) (W i ++ B)).card := by omega
  have hall' : ((A.fullImage B).card : ℝ) ≤ d + (d₀ : ℝ) +
      (A.act (A.act (A.fullImage B) v) (W i ++ B)).card := by exact_mod_cast hall
  linarith only [hall']

theorem program_drift (v s : List ι) (hret : A.act (A.fullImage B) v ⊆ A.fullImage B)
    (hv : A.rank B - (A.act (A.fullImage B) v).card ≤ d) :
    let μ := referenceRow A B p W
    (∑ x, |(p.mean fun i => A.pushRow (v ++ (W i ++ B) ++ s) μ x) - A.pushRow s μ x|) ≤
      (A.rank B : ℝ) * (n : ℝ) ^ (-12 : ℝ) ∧
    (∑ x, |A.pushRow s μ x - counts A (A.fullImage B) s x|) ≤ 2 * (d₀ : ℝ) ∧
    ∀ i, (∑ x, |counts A (A.fullImage B) (v ++ (W i ++ B) ++ s) x -
      counts A (A.fullImage B) s x|) ≤ 2 * ((d : ℝ) + d₀) := by
  intro μ
  have ht : ∑ x, A.pushRow v μ x = A.rank B := by
    rw [DFA.pushRow_sum]
    exact reference_sum
  let z := fun i => A.pushRow (W i ++ B) (A.pushRow v μ)
  constructor
  · have hd : massAbs ((fun x => p.mean fun i => z i x) - μ) ≤
        (A.rank B : ℝ) * (n : ℝ) ^ (-12 : ℝ) :=
      f.reference_drift (push_nonneg A (fun _ => reference_nonneg _) v) ht
    have h := (push_lone A s _ μ).trans hd
    simp only [massAbs, Pi.sub_apply] at h
    simp_rw [push_mean A s p z] at h
    simpa only [z, DFA.pushRow_append] using h
  constructor
  · exact (push_lone A s μ (setRow (A.fullImage B))).trans f.reference_close
  · intro i
    have h := (push_lone A s _ _).trans (f.program_loss v hret hv i)
    simpa only [counts, DFA.pushRow_append, massAbs, Pi.sub_apply] using h

end FullInput

end Cerny.Scale
