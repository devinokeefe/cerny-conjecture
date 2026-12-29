module

public import Cerny.RecordsFullInput
public import Cerny.ChartLocal
public import Cerny.ChartCap

/-!
# S2. A reference row for the return mixer

Use the unnormalized mean counting row after a uniform input on the
chart. Mixing compares this row to the result from every other input.
This is enough for the drift bound on deterministic lists.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Chart

universe u

variable {n : ℕ} {ι : Type u} {Ω : Type} [Fintype Ω]
    {A : DFA ι (Fin n)} {B : List ι} {p : FiniteLaw Ω} {W : Ω → List ι}
    {H b d d₀ : ℕ} {α δ : ℝ}

def referenceRow (A : DFA ι (Fin n)) (B : List ι) (p : FiniteLaw Ω)
    (W : Ω → List ι) : Fin n → ℝ :=
  meanCounts A (A.fullImage B) p (fun i => W i ++ B)

theorem reference_nonneg (x : Fin n) : 0 ≤ referenceRow A B p W x :=
  meanCounts_nonneg _ _ _ _ _

theorem reference_sum : ∑ x, referenceRow A B p W x = A.rank B :=
  sum_meanCounts _ _ _ _

theorem reference_eq (x : Fin n) :
    referenceRow A B p W x = A.rank B *
      (A.wordLaw p (fun i => W i ++ B) (FiniteLaw.uniformOn (A.fullImage B)
        (A.fullImage_nonempty B))).wt x :=
  meanCounts_eq A (A.fullImage_nonempty B) p _ x

namespace FullInput

variable (f : FullInput A B H b d d₀ α δ p W)
include f

theorem early_real (i : Ω) :
    (A.rank B : ℝ) - (A.act (A.fullImage B) (W i ++ B)).card ≤ d₀ := by
  have he := f.early i
  rw [DFA.rank, DFA.rank, DFA.fullImage_append] at he
  rw [DFA.rank, sub_le_iff_le_add]
  exact_mod_cast (by omega : (A.fullImage B).card ≤ d₀ +
    (A.act (A.fullImage B) (W i ++ B)).card)

theorem reference_close :
    massAbs (referenceRow A B p W - setRow (A.fullImage B)) ≤ 2 * (d₀ : ℝ) := by
  have hR := A.fullImage_nonempty B
  have hu := uniform_return (A := A) p (fun i => W i ++ B) hR
    (fun i => (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset _ _))
    (f.early_real)
  have hc := meanCounts_error hR hR 1 hu
  have hr : ((A.fullImage B).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr hR)).ne'
  simpa only [massAbs, Pi.sub_apply, referenceRow, Nat.cast_one, one_mul, sub_self,
    abs_zero, zero_add, mul_div_cancel₀ _ hr] using hc

theorem reference_input (a : FiniteLaw (Fin n)) :
    ∑ x, |(A.rank B : ℝ) * (A.wordLaw p (fun i => W i ++ B) a).wt x -
      referenceRow A B p W x| ≤ (A.rank B : ℝ) * (n : ℝ) ^ (-12 : ℝ) := by
  let F := FiniteLaw.uniformOn (A.fullImage B) (A.fullImage_nonempty B)
  have hm := (f.mixer.suffix B).inputs a F
  have h := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (A.rank B) : (0 : ℝ) ≤ A.rank B)
  simp only [reference_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (A.rank B)),
    ← Finset.mul_sum]
  exact h

theorem reference_coordinate (x : Fin n) :
    ∑ y, |(A.rank B : ℝ) * (outputLaw A p (fun i => W i ++ B) x).wt y -
      referenceRow A B p W y| ≤ (A.rank B : ℝ) * (n : ℝ) ^ (-12 : ℝ) := by
  have h := f.reference_input (FiniteLaw.point x)
  rw [wordLaw_eq] at h
  have he : (FiniteLaw.point x).mixture (outputLaw A p (fun i => W i ++ B)) =
      outputLaw A p (fun i => W i ++ B) x := by
    apply FiniteLaw.eq_of_wt_eq
    funext y
    rw [FiniteLaw.wt_mixture, FiniteLaw.mean_point]
  rwa [he] at h

theorem reference_drift {a : Fin n → ℝ} (ha : ∀ y, 0 ≤ a y)
    (ht : ∑ y, a y = A.rank B) :
    ∑ x, |(p.mean fun i => A.pushRow (W i ++ B) a x) - referenceRow A B p W x| ≤
      (A.rank B : ℝ) * (n : ℝ) ^ (-12 : ℝ) := by
  have hp : 0 < (A.rank B : ℝ) := Nat.cast_pos.mpr (A.rank_pos B)
  let ν : FiniteLaw (Fin n) := {
    wt := fun y => a y / A.rank B
    nonneg := fun y => div_nonneg (ha y) hp.le
    sum_eq_one := by rw [← Finset.sum_div, ht, div_self hp.ne']
  }
  have he (x : Fin n) :
      (A.rank B : ℝ) * (A.wordLaw p (fun i => W i ++ B) ν).wt x =
        p.mean fun i => A.pushRow (W i ++ B) a x := by
    rw [DFA.wt_wordLaw, ← p.mul_mean]
    apply congrArg p.mean
    funext i
    rw [FiniteLaw.mean, Finset.mul_sum, DFA.pushRow_apply]
    apply Finset.sum_congr rfl
    intro y _
    change (A.rank B : ℝ) * (a y / (A.rank B : ℝ) * flag _) = _
    rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
    by_cases h : A.evalFrom y (W i ++ B) = x <;> simp [h, flag]
  simpa only [he] using f.reference_input ν

end FullInput

end Cerny.Scale
