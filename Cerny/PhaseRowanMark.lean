module

public import Cerny.PhaseRowanEarly
public import Cerny.RowanFloor
public import Cerny.CorrectionTransport

/-!
# Rowan (3). The stopped row cannot lose its marks early
-/

@[expose] public section

namespace Cerny.Rowan

open Finset Stat

variable {n C C₀ B k K : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {p : Fin n → ℝ} {G F : Draw ι}
    {w : List ι} {α b p₀ ρ R u c D ρ₀ : ℝ}

theorem Floor.stays (f : Floor A Y U F p C₀ c D ρ₀) {v : List ι}
    (hv : A.act Y v ⊆ Y) : ∀ x ∉ Y, A.pushRow v p x = 0 := by
  have hp : rowSupport p ⊆ Y := support_subset_iff.mpr
    (fun y hy => f.outside y (fun hy' => hy (f.subset hy')))
  exact support_subset_iff.mp ((pushRow_support (A := A) v hp).trans hv)

/-- R3.6. Every path of the stated cost has a marked coordinate.
This is uniform in the choice of the path, before the fresh mixer. -/
theorem Readout.early (z : Readout A Y V p G w T C B k K α b p₀ ρ R)
    (f : Floor A Y U F p C₀ c D ρ₀)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hα : 1 < α * n) (hu : 0 ≤ u) (hu' : 100 * (k : ℝ) * u ≤ 1)
    (v : List ι) (hv : A.act Y v ⊆ Y)
    (hgap : ((n : ℝ) + 1) * ((R + 2) *
      (p₀ * ((v.length : ℝ) + n + C) + ρ)) < α * n) :
    ∃ x ∈ Y, Mark (2 * k) u (A.pushRow v p) x := by
  by_contra! hz
  obtain ⟨Z, hZ⟩ := exists_rounded (f.row_nonneg v) (f.stays hv) hz
  obtain ⟨S, hn, hl, he⟩ := z.menu_fails hc hs hα Z
  apply (not_le_of_gt hgap)
  apply he.trans
  have hp := z.slope
  have hρ := z.error
  have hR : 0 < R + 2 := by linarith only [z.constant]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show (S.card : ℝ) ≤ (n : ℝ) + 1 by exact_mod_cast hn)
    (by positivity))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro g hg
  apply (z.wrong hZ hu hu' g).trans
  apply mul_le_mul_of_nonneg_left _ hR.le
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl (Nat.cast_le.mpr (hl g hg))) le_rfl) hp) le_rfl

end Cerny.Rowan
