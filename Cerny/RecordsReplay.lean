module

public import Cerny.RecordsCountCalibration

/-!
# S2. Calibrating the count row by an independent replay

The rank loss to a second execution is an unconditional estimate.
The original and the independent copy have the same mean rank.
No concentration input for this rank is needed.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Chart Cerny.Stat

universe u

variable {n H b d d₀ : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {B : List ι}
    {Ω Λ : Type} [Fintype Ω] [Fintype Λ] {α δ : ℝ}
    {p : FiniteLaw Ω} {W : Ω → List ι}

namespace FullInput

variable (f : FullInput A B H b d d₀ α δ p W)
include f

theorem replay (e : FiniteLaw Λ) (V : Λ → List ι) (C : ℝ)
    (hl : let T := fun i => A.act (A.fullImage B) (V i)
      mass e T - mass ((e.prod p).prod e)
        (fun i => A.act (T i.1.1) ((W i.1.2 ++ B) ++ V i.2)) ≤ C) :
    let μ := referenceRow A B p W
    let T := fun i => A.act (A.fullImage B) (V i)
    let q := mass e T / A.rank B
    e.mean (fun i => ∑ x, |q * A.pushRow (V i) μ x - setRow (T i) x|) ≤ 1 + 2 * C := by
  intro μ T q
  let r := mass e T
  let G := fun i => W i ++ B
  let count := fun (k : Λ × Ω) (i : Λ) =>
    ((A.act (T k.1) (G k.2 ++ V i)).card : ℝ)
  have hstep (i : Λ) :
      (∑ x, |q * A.pushRow (V i) μ x - setRow (T i) x|) ≤
        r * (n : ℝ) ^ (-12 : ℝ) + (r + (T i).card -
          2 * (e.prod p).mean (fun k => count k i)) := by
    have hsub (j : Λ) (k : Ω) : A.act (T j) (G k ++ V i) ⊆ T i := by
      rw [DFA.act_append]
      have hg : A.act (T j) (G k) ⊆ A.fullImage B :=
        (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset _ _)
      exact A.act_mono hg _
    have hm := mean_calibration (t := e) (T := T) ((f.mixer.suffix B).suffix (V i))
      (A.fullImage B) (A.fullImage_nonempty B) (T i) hsub
    unfold μ referenceRow
    rw [push_meanCounts]
    exact hm
  have hs := e.mean_mono hstep
  simp only [FiniteLaw.mean_add, FiniteLaw.mean_sub, FiniteLaw.mean_const,
    FiniteLaw.mul_mean] at hs
  rw [e.mean_comm (e.prod p) (fun i k => count k i)] at hs
  change r - ((e.prod p).prod e).mean (fun i => count i.1 i.2) ≤ C at hl
  rw [FiniteLaw.mean_prod] at hl
  have hn : 1 ≤ (n : ℝ) := by
    have h := A.card_pos
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have ht : r * (n : ℝ)^(-12:ℝ) ≤ 1 := mass_tiny e T hn
  have he : (e.mean fun i => ((T i).card : ℝ)) = r := rfl
  linarith only [ht, hl, hs, he]

end FullInput

end Cerny.Scale
