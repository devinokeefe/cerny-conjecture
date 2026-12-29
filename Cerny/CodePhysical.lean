module

public import Cerny.Code
public import Cerny.CorrectionShift
public import Cerny.RecordsPrice

/-!
# Case B, §§6.4 and 7. Physical terminal cells

A terminal word partitions the state set by its output labels. Any subset
of these labels can be retained. Readings count input multiplicities exactly.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ α Ω : Type*} [Fintype σ] [DecidableEq σ]
    {A : DFA α σ} {R X Y : Finset σ} {v ℓ w : List α}

/-- Physical multiplicity at the output of a word. -/
theorem counts_apply (A : DFA α σ) (R : Finset σ) (v : List α) (x : σ) :
    counts A R v x = ∑ y ∈ R, flag (A.evalFrom y v = x) := by
  rw [← sum_setRow_mul R (fun y => flag (A.evalFrom y v = x)), counts, DFA.pushRow_apply]
  exact Finset.sum_congr rfl fun y _ => by
    by_cases h : A.evalFrom y v = x <;> simp [h]

/-- B7.0.1. The full ℓ¹ terminal defect counts all duplicate and missed
labels, including those lost by an arbitrarily long terminal word. -/
theorem terminal_defect (A : DFA α σ) (R : Finset σ) (v ℓ : List α) :
    (∑ x ∈ A.fullImage ℓ, |counts A R (v ++ ℓ) x - 1|) =
      R.card + (A.rank ℓ : ℝ) - 2 * (A.act R (v ++ ℓ)).card := by
  let D := A.act R (v ++ ℓ)
  have hd : D ⊆ A.fullImage ℓ := (A.act_subset_fullImage R _).trans
    (A.fullImage_append_subset v ℓ)
  have hentry (x : σ) : |counts A R (v ++ ℓ) x - 1| =
      counts A R (v ++ ℓ) x + 1 - 2 * setRow D x := by
    by_cases hx : x ∈ D
    · rw [abs_of_nonneg (sub_nonneg.mpr (one_le_counts hx)), setRow, ite_eq_left hx]
      ring
    · simp [counts_zero_outside hx, setRow, hx]
  have htotal : ∑ x ∈ A.fullImage ℓ, counts A R (v ++ ℓ) x = R.card := by
    refine Eq.trans ?_ (counts_total A R (v ++ ℓ))
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hn =>
      counts_zero_outside (fun hx => hn (hd hx))
  have hdist : ∑ x ∈ A.fullImage ℓ, setRow D x = D.card := by
    refine Eq.trans ?_ (sum_setRow D)
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hn =>
      ite_eq_right (fun hx => hn (hd hx))
  simp only [hentry, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, mul_one, htotal, hdist, DFA.rank, D]

namespace Cells

/-- Cells indexed by the retained output labels of the terminal word. -/
def physical (A : DFA α σ) (W : Ω → List α) (ℓ : List α) (Y : Finset σ) :
    Cells Ω σ (↥Y) where
  hit i t x := A.evalFrom x (W i ++ ℓ) = t.val
  single i x := by
    rw [Finset.sum_coe_sort Y (fun y => flag (A.evalFrom x (W i ++ ℓ) = y))]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => flag_nonneg _)).trans_eq (FiniteLaw.sum_flag_self _)

omit [DecidableEq σ] in
theorem physical_hit (A : DFA α σ) (W : Ω → List α) (ℓ : List α) (Y : Finset σ)
    (i : Ω) (t : ↥Y) (x : σ) :
    (physical A W ℓ Y).hit i t x ↔ A.evalFrom x (W i ++ ℓ) = t.val := Iff.rfl

theorem physical_read (A : DFA α σ) (W : Ω → List α) (ℓ : List α) (Y : Finset σ)
    (i : Ω) (t : ↥Y) (b : σ → ℝ) :
    (physical A W ℓ Y).read i t b = A.pushRow (W i ++ ℓ) b t.val := by
  rw [read, DFA.pushRow_apply]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : A.evalFrom x (W i ++ ℓ) = t.val <;> simp [physical_hit, h]

/-- B7.0.2. A terminal subset has no larger absolute deviation than the
full terminal partition. -/
theorem physical_defect (W : Ω → List α) (hY : Y ⊆ A.fullImage ℓ)
    (R : Finset σ) (v : List α) (i : Ω) :
    massAbs ((physical A W ℓ Y).discrepancy i (counts A R v)) ≤
      R.card + (A.rank ℓ : ℝ) - 2 * (A.act R (v ++ W i ++ ℓ)).card := by
  rw [← terminal_defect A R (v ++ W i) ℓ]
  have he (t : ↥Y) : (physical A W ℓ Y).discrepancy i (counts A R v) t =
      counts A R (v ++ W i ++ ℓ) t.val - 1 := by
    simp only [discrepancy, Pi.sub_apply, readMap_apply, physical_read, counts,
      DFA.pushRow_append]
  simp only [massAbs, he]
  rw [Finset.sum_coe_sort Y (fun x => |counts A R (v ++ W i ++ ℓ) x - 1|)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hY (fun _ _ _ => abs_nonneg _)

/-- B7.0.3. The full family of priced histories satisfies the Part 7
mask assumptions with no cost for a particular choice of witness. -/
theorem masks_of_terminal_price (W : Ω → List α) (X : Finset σ) (hY : Y ⊆ A.fullImage ℓ)
    {p M : ℝ} {T : ℕ} (hp : A.PriceMinimizer p w)
    (hprot : A.Protected (A.fullImage w) T)
    (hcost : ∀ v : List α, v.length ≤ T → ∀ i,
      (A.rank ℓ : ℝ) - A.rank w + 2 * (p * (v ++ W i ++ ℓ).length) ≤ M) :
    MaskConditions (physical A W ℓ Y) X (History A (setRow (A.fullImage w)) X T) M := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨v, _, rfl⟩ := hb.witness
    exact IntegralRow.push _ _ (setRow_integral _)
  · intro b hb
    have hx := support_subset_iff.mp hb.support
    obtain ⟨v, hv, rfl⟩ := hb.witness
    have hu := setRow_unit (A.act (A.fullImage w) v)
    rw [push_setRow_of_inj (hprot _ hv)] at hx ⊢
    exact ⟨hu.nonneg, hu.le_one, hx⟩
  · intro b hb i
    obtain ⟨v, hv, rfl⟩ := hb.witness
    refine (physical_defect W hY (A.fullImage w) v i).trans ?_
    have h := hcost v hv i
    unfold DFA.rank at h ⊢
    linarith [hp.loss_image (v ++ W i ++ ℓ)]

end Cells

end Cerny
