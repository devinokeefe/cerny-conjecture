module

public import Cerny.PhaseDatum
public import Cerny.PhaseSelect

/-!
# B.2. From a square envelope to terminal records

Discard cells with envelope larger than 100 times the total envelope
budget divided by the number of origins. Each retained generator then
has a small second moment, even when several generators use the same
terminal output.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset

variable {ι Ω R Q : Type*} [Fintype Ω] [Fintype R] [Nonempty R]
    [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
/-- B.2.69. Selecting retained labels before choosing the column basis. -/
theorem good_labels (U : Finset Q) (q : Q → ℝ) (D : ℝ) (r : ℕ)
    (hr : 0 < r) (hD : 0 < D) (hq : ∀ y, 0 ≤ q y) (hsum : ∑ y ∈ U, q y ≤ D) :
    ∃ Y : Finset Q, Y ⊆ U ∧ 100 * (U \ Y).card ≤ r ∧ ∀ y ∈ Y, q y ≤ 100 * D / r := by
  let Y := U.filter fun y => q y ≤ 100 * D / r
  let S := U \ Y
  refine ⟨Y, filter_subset _ _, ?_, fun y hy => (mem_filter.mp hy).2⟩
  have hs : ∑ _ ∈ S, 100 * D / (r : ℝ) ≤ D := by
    apply le_trans _ hsum
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show S ⊆ U from sdiff_subset) (fun y _ _ => hq y))
    apply sum_le_sum
    intro y hy
    have h := mem_sdiff.mp hy
    exact le_of_not_gt fun ht => h.2 (mem_filter.mpr ⟨h.1, ht.le⟩)
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hr'] at hs
  have h : 100 * (S.card : ℝ) ≤ r := by
    apply le_of_mul_le_mul_left _ hD
    linarith
  exact_mod_cast h

namespace Rows

variable (M : Rows Ω R Q) {A : DFA ι Q} {price : ℕ → ℝ} {E : ℝ}

def reading (A : DFA ι Q) (v : List ι) (y : Q) (w : List ι) : ℝ :=
  let b := cell R (fun x => A.evalFrom x v) y
  (M.push (fun x => A.evalFrom x w)).C b b

/-- B.2.70. Packing and the change of order of summation preserve the
exact total expected loss. -/
theorem mean_record_loss (d : Tests A R price E) :
    M.law.mean (fun ω => recordLoss (d.encode (M.X ω))) =
      ∑ p ∈ d.S, M.reading A d.terminal p.2 p.1 := by
  simp_rw [Tests.loss_eq]
  rw [FiniteLaw.mean_sum]
  apply sum_congr rfl
  intro p _
  unfold reading
  simp only [C_self, row_cell]
  rfl

/-- B.2.71. Choose the good labels, a short spanning family and an injection
into the n record slots. Only the bound on each generator is used. -/
theorem tests_of_envelope (A : DFA ι Q) (price : ℕ → ℝ) (E : ℝ)
    (hr : Fintype.card R ≤ Fintype.card Q)
    (v : List ι) (hv : price v.length ≤ 21 * E ^ 2)
    (q : Q → ℝ) {D : ℝ} (hD : 0 < D) (hq : ∀ y, 0 ≤ q y)
    (hsum : ∑ y ∈ A.fullImage v, q y ≤ D)
    (henv : ∀ y (w : List ι), w.length < Fintype.card Q → M.reading A v y w ≤ q y) :
    ∃ d : Tests A R price E, M.law.mean (fun ω => recordLoss (d.encode (M.X ω))) ≤
      Fintype.card Q * (100 * D / Fintype.card R) := by
  obtain ⟨Y, hY, hbad, hsmall⟩ :=
    good_labels (A.fullImage v) q D (Fintype.card R) Fintype.card_pos hD hq hsum
  obtain ⟨S, hsize, hshort, hspan⟩ :=
    A.mixed_column_generators Y (outputColumn A v)
  obtain ⟨e⟩ := index_embedding S hsize
  let d : Tests A R price E := ⟨hr, v, hv, Y, hY, hbad, S, e, hshort, hspan⟩
  refine ⟨d, ?_⟩
  rw [mean_record_loss]
  calc
    _ ≤ ∑ _ ∈ S, 100 * D / Fintype.card R := by
      apply sum_le_sum
      intro p hp
      exact (henv p.2 p.1 (hshort p hp).1).trans (hsmall p.2 (hshort p hp).2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)

end Rows

end Cerny.Phase
