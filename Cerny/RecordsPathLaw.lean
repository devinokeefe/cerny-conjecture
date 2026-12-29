module

public import Cerny.RecordsCalibration
public import Mathlib.Algebra.BigOperators.Fin

/-!
# S2. Uniform suffixes of a fixed path

The list keeps repeated suffixes. A uniform index, independent of
the mixer, gives precisely its averaged translated reference row.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Chart

universe u

variable {n : ℕ} {ι : Type u} {Ω : Type} [Fintype Ω]
    (A : DFA ι (Fin n)) (B : List ι) (p : FiniteLaw Ω) (W : Ω → List ι)

def suffixLaw (ts : List (List ι)) (ht : 0 < ts.length) : FiniteLaw (Fin ts.length) :=
  FiniteLaw.uniformOn Finset.univ (show (Finset.univ : Finset (Fin ts.length)).Nonempty from
    ⟨⟨0, ht⟩, Finset.mem_univ _⟩)

theorem suffix_mean (ts : List (List ι)) (ht : 0 < ts.length) (f : Fin ts.length → ℝ) :
    ts.length * (suffixLaw ts ht).mean f = ∑ j, f j := by
  have hp : (ts.length : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  unfold suffixLaw
  erw [FiniteLaw.mean_uniformOn, Finset.card_univ, Fintype.card_fin,
    ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

theorem translate_eq (μ : Fin n → ℝ) (ts : List (List ι)) (y : Fin n) :
    translateSum A μ ts y = ∑ j : Fin ts.length, A.pushRow (ts.get j) μ y := by
  induction ts with
  | nil => simp [translateSum]
  | cons t ts ih =>
    rw [translateSum, Pi.add_apply, ih]
    exact (Fin.sum_univ_succ (fun j : Fin (ts.length + 1) =>
      A.pushRow ((t :: ts).get j) μ y)).symm

theorem suffix_average (ts : List (List ι)) (ht : 0 < ts.length) (y : Fin n) :
    translateSum A (referenceRow A B p W) ts y =
      ts.length * meanCounts A (A.fullImage B) (p.prod (suffixLaw ts ht))
        (fun i => (W i.1 ++ B) ++ ts.get i.2) y := by
  rw [translate_eq, ← suffix_mean ts ht]
  unfold referenceRow
  simp_rw [push_meanCounts]
  unfold meanCounts
  rw [p.mean_prod, p.mean_comm]

end Cerny.Scale
