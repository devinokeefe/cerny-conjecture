module

public import Cerny.RecordsOccupancy

/-!
# S2. A bad-visit estimate for the route mixer

The frequency of visiting a low coordinate of the reference row is
small from every physical input. In the full chart, a failure in a
coordinate of size below one contributes directly to its ℓ¹ error.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Chart Cerny.Stat

universe u

variable {n : ℕ} {ι : Type u} {Ω : Type} [Fintype Ω]
    {A : DFA ι (Fin n)} {B : List ι} {p : FiniteLaw Ω} {W : Ω → List ι}
    {H b d d₀ : ℕ} {α δ τ : ℝ}

theorem rank_tiny (A : DFA ι (Fin n))
    (hn : 1 ≤ (n : ℝ)) (B : List ι) :
    (A.rank B : ℝ) * (n : ℝ) ^ (-12 : ℝ) ≤ 1 := by
  have h := mass_tiny (FiniteLaw.point ()) (fun _ => A.fullImage B) hn
  simpa only [mass, FiniteLaw.mean_const, DFA.rank] using h

namespace FullInput

variable (f : FullInput A B H b d d₀ α δ p W)
include f

theorem low_mass (hτ : 0 < τ) (x : Fin n) :
    (A.rank B : ℝ) * τ * p.prob (fun i =>
      referenceRow A B p W (A.evalFrom x (W i ++ B)) < 1 - τ / 2) ≤ 8 * (d₀ : ℝ) := by
  let μ := referenceRow A B p W
  let m := (A.rank B : ℝ)
  let P := outputLaw A p (fun i => W i ++ B) x
  have hn : 1 ≤ (n : ℝ) := by
    have h := A.card_pos
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hdiff (y : Fin n) : m * P.wt y ≤ μ y + 1 := by
    have h := Finset.single_le_sum (f := fun z => |m * P.wt z - μ z|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
    have hb := (le_abs_self _).trans ((h.trans (f.reference_coordinate x)).trans
      (rank_tiny A hn B))
    linarith only [hb]
  have hzero (y : Fin n) (hy : y ∉ A.fullImage B) : P.wt y = 0 := by
    have hne (i : Ω) : A.evalFrom x (W i ++ B) ≠ y := by
      intro he
      rw [DFA.evalFrom_of_append] at he
      exact hy (A.mem_fullImage.mpr ⟨_, he⟩)
    simp [P, outputLaw, FiniteLaw.wt_transport, flag, hne]
  have hstep (y : Fin n) : m * τ * (P.wt y * flag (μ y < 1 - τ / 2)) ≤
      4 * |μ y - setRow (A.fullImage B) y| := by
    have hpos := mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num)
      (abs_nonneg (μ y - setRow (A.fullImage B) y))
    by_cases hy : y ∈ A.fullImage B
    · by_cases h : μ y < 1 - τ / 2
      · have hm : m * P.wt y ≤ 2 := by linarith only [hdiff y, h, hτ]
        rw [flag, ite_eq_left h, mul_one, setRow, ite_eq_left hy]
        linarith only [h, neg_le_abs (μ y - 1), mul_le_mul_of_nonneg_right hm hτ.le]
      · simpa only [flag, ite_eq_right h, mul_zero] using hpos
    simpa only [hzero y hy, zero_mul, mul_zero] using hpos
  have he : p.prob (fun i => μ (A.evalFrom x (W i ++ B)) < 1 - τ / 2) =
      P.mean (fun y => flag (μ y < 1 - τ / 2)) :=
    (p.mean_transport (fun i => A.evalFrom x (W i ++ B))
      (fun y => flag (μ y < 1 - τ / 2))).symm
  change m * τ * p.prob (fun i => μ (A.evalFrom x (W i ++ B)) < 1 - τ / 2) ≤ _
  rw [he, FiniteLaw.mean, Finset.mul_sum]
  apply (Finset.sum_le_sum (fun y _ => hstep y)).trans
  rw [← Finset.mul_sum]
  have hc : ∑ y, |μ y - setRow (A.fullImage B) y| ≤ 2 * (d₀ : ℝ) :=
    f.reference_close
  linarith only [hc]

theorem low_prob {K : ℕ} (hτ : 0 < τ)
    (hk : (2 : ℝ) ^ K * (8 * (d₀ : ℝ)) ≤ A.rank B * τ) (x : Fin n) :
    (2 : ℝ) ^ K * p.prob (fun i =>
      referenceRow A B p W (A.evalFrom x (W i ++ B)) < 1 - τ / 2) ≤ 1 := by
  have hm : 0 < (A.rank B : ℝ) := Nat.cast_pos.mpr (A.rank_pos B)
  apply le_of_mul_le_mul_left _ (mul_pos hm hτ)
  rw [mul_one]
  exact (mul_left_comm _ _ _).trans_le
    ((mul_le_mul_of_nonneg_left (f.low_mass hτ x) (by positivity : 0 ≤ (2:ℝ)^K)).trans hk)

end FullInput

end Cerny.Scale
