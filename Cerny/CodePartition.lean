module

public import Cerny.CodeRetention
public import Cerny.ChartTerminal

/-!
# Case B, Part 6.4. Selecting the retained cells

Discard every large fibre and every fibre above the calibration
threshold. The selected labels form a single fixed subset, used for
all later commands regardless of their effect on the partition.
-/

@[expose] public section
noncomputable section

namespace Cerny.Chart

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    {A : DFA α σ} {R : Finset σ} {W : Ω → List α}
    {d : FiniteLaw Ω} {p E τ : ℝ} {K : ℕ}

theorem fibre_total (A : DFA α σ) (ℓ : List α) (Y : Finset σ) :
    (∑ y ∈ Y, ((fibre A ℓ y).card : ℝ)) ≤ Fintype.card σ := by
  have hd : (Y : Set σ).PairwiseDisjoint (fibre A ℓ) := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    exact fun _ hx hy => hxy ((mem_fibre.mp hx).symm.trans (mem_fibre.mp hy))
  have h := Finset.card_le_univ (Y.biUnion (fibre A ℓ))
  rw [Finset.card_biUnion hd] at h
  exact_mod_cast h

namespace Terminal

variable (q : Terminal A R d W τ p E)

def retain (K : ℕ) : Finset σ :=
  (A.fullImage q.ℓ).filter (fun y => (fibre A q.ℓ y).card ≤ K ∧
    A.pushRow q.ℓ (meanCounts A R d W) y ≤ 1 + τ)

theorem sub (K : ℕ) : q.retain K ⊆ A.fullImage q.ℓ := Finset.filter_subset _ _

theorem retained_size (y : σ) (hy : y ∈ q.retain K) : (fibre A q.ℓ y).card ≤ K :=
  (Finset.mem_filter.mp hy).2.1

theorem retained_test (y : σ) (hy : y ∈ q.retain K) :
    A.pushRow q.ℓ (meanCounts A R d W) y ≤ 1 + τ :=
  (Finset.mem_filter.mp hy).2.2

theorem charge (hk : 0 < K) (ht : 0 < τ) (y : σ) (hy : y ∈ A.fullImage q.ℓ) :
    (1 : ℝ) ≤ setRow (q.retain K) y + (fibre A q.ℓ y).card * (K : ℝ)⁻¹ +
      |A.pushRow q.ℓ (meanCounts A R d W) y - 1| * τ⁻¹ := by
  have hz := (setRow_unit (q.retain K)).nonneg y
  by_cases hs : (fibre A q.ℓ y).card ≤ K
  · by_cases hu : A.pushRow q.ℓ (meanCounts A R d W) y ≤ 1 + τ
    · have he : y ∈ q.retain K := Finset.mem_filter.mpr ⟨hy, hs, hu⟩
      rw [setRow, ite_eq_left he]
      exact (le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [← div_eq_mul_inv, one_le_div ht]
      refine le_trans ?_ (le_abs_self _)
      linarith
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_left hz)
    rw [← div_eq_mul_inv, one_le_div (Nat.cast_pos.mpr hk)]
    exact Nat.cast_le.mpr (le_of_not_ge hs)

/-- B6.4.5. Lower and upper retained counts. -/
theorem bounds (hk : 0 < K) (ht : 0 < τ) :
    (R.card : ℝ) - 3 * E ≤ (q.retain K).card +
      (Fintype.card σ : ℝ) / K + 9 * E / τ ∧
      ((q.retain K).card : ℝ) ≤ R.card + 3 * E := by
  have hq := abs_le.mp q.rank
  have hs : (∑ x ∈ A.fullImage q.ℓ, setRow (q.retain K) x) = (q.retain K).card := by
    refine Eq.trans ?_ (sum_setRow _)
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
      ite_eq_right fun hy => hx (q.sub K hy)
  have h := Finset.sum_le_sum (s := A.fullImage q.ℓ) (q.charge hk ht)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hs, ← Finset.sum_mul, ← Finset.sum_mul] at h
  unfold DFA.rank at hq
  constructor
  · rw [div_eq_mul_inv, div_eq_mul_inv]
    refine le_trans (le_trans ?_ h) (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (fibre_total _ _ _) (by positivity)))
      (mul_le_mul_of_nonneg_right q.defect (by positivity)))
    linarith [hq.1]
  · exact (Nat.cast_le.mpr (Finset.card_le_card (q.sub K))).trans (by linarith [hq.2])

end Terminal

end Cerny.Chart
