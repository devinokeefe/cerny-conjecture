module

public import Cerny.CorrectionStep

/-!
# S2(8)–(11). Static clipping and comparison with the integer row

Only the old comparison row needs to be integer. The total variation of
the two comparison rows, plus the errors at their endpoints, pays for
all labels which leave every common band.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse.Band

open Finset

theorem min_contract (x y z : ℝ) : |min x z - min y z| ≤ |x - y| := by
  rcases le_total x z with hx | hx <;> rcases le_total y z with hy | hy
  · rw [min_eq_left hx, min_eq_left hy]
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (sub_nonpos.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hy),
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · rw [min_eq_right hx, min_eq_right hy, sub_self, abs_zero]
    exact abs_nonneg _

theorem clipped_small {x y n n' θ : ℝ} (j : ℕ) (hn : ∃ k : ℕ, n = k)
    (h : |x - n| + |n' - n| + |y - n'| ≤ θ^2) :
    Small j θ (min x j) (min y j) := by
  obtain ⟨k, rfl⟩ := hn
  refine ⟨min k j, min_le_right _ _, ?_, ?_⟩
  · rw [Nat.cast_min]
    apply (min_contract _ _ _).trans
    linarith only [h, abs_nonneg (n' - k), abs_nonneg (y - n')]
  · rw [Nat.cast_min]
    apply (min_contract _ _ _).trans
    linarith only [h, abs_sub_le y n' (k : ℝ), abs_nonneg (x - k)]

variable {σ Ω : Type*} [Fintype σ] [Fintype Ω]
    {j : ℕ} {θ d d₀ δ : ℝ} {X Y N N' : σ → ℝ}

theorem clipped_count (j : ℕ) (hθ : 0 < θ) (hd : d₀ ≤ d)
    (hn : ∀ x, ∃ k : ℕ, N x = k)
    (ho : (∑ x, |X x - N x|) ≤ 2 * d₀)
    (hu : (∑ x, |Y x - N' x|) ≤ 2 * d₀)
    (hv : (∑ x, |N' x - N x|) ≤ 2 * (d + d₀)) :
    ((active j θ (fun x => min (X x) j) (fun x => min (Y x) j)).card : ℝ) ≤ 8 * d / θ^2 := by
  classical
  let I := active j θ (fun x => min (X x) j) (fun x => min (Y x) j)
  let g := fun x => |X x - N x| + |N' x - N x| + |Y x - N' x|
  have hi (x : σ) (hx : x ∈ I) : θ^2 ≤ g x := by
    exact le_of_not_gt fun h => (mem_filter.mp hx).2 (clipped_small j (hn x) h.le)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _x ∈ I, θ^2 := by simp [I]
    _ ≤ ∑ x ∈ I, g x := sum_le_sum hi
    _ ≤ ∑ x, g x := sum_le_sum_of_subset_of_nonneg (subset_univ I) fun x _ _ => by
      unfold g
      positivity
    _ ≤ 8 * d := by
      simp only [g, sum_add_distrib]
      linarith only [ho, hu, hv, hd]

theorem clipped_drift (t : FiniteLaw Ω) {x : ℝ} {Y : Ω → ℝ}
    (hδ : 0 ≤ δ) (h : t.mean Y - x ≤ δ) (j : ℕ) :
    t.mean (fun i => min (Y i) j) - min x j ≤ δ := by
  rcases le_total x (j : ℝ) with hx | hx
  · rw [min_eq_left hx]
    exact (sub_le_sub (t.mean_mono fun i => min_le_left _ _) le_rfl).trans h
  · rw [min_eq_right hx]
    exact (sub_nonpos.mpr (t.mean_le fun i => min_le_right _ _)).trans hδ

end Cerny.Sparse.Band
