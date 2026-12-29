module

public import Cerny.CorrectionBounds
public import Cerny.CorrectionTV

/-!
# Case B, §8.2. Suffix averaging of the terminal kernel

The random suffix consists of sampled deterministic words. We average
the kernel after applying the same word to both entries.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ α Ω ι Λ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype Ω] [Fintype ι] [Fintype Λ]
    {X : Finset σ} {A : DFA α σ}

/-- B8.2.22. Row sums after suffix averaging. -/
theorem meanKernel_row (A : DFA α σ) (q : FiniteLaw Λ) (B : Λ → List α)
    (K : σ → σ → ℝ) (X : Finset σ) (v : List α) (x : σ) :
    (∑ y, counts A X v y * meanKernel A q B K x y) =
      q.mean fun j => ∑ y, counts A X (v ++ B j) y * K (A.evalFrom x (B j)) y := by
  simp only [counts_pairing, meanKernel, q.mean_sum, DFA.evalFrom_of_append]

/-- B8.2.23. Absolute row deficits pass to a common independent suffix. -/
theorem meanKernel_deficit (A : DFA α σ) (q : FiniteLaw Λ) (B : Λ → List α)
    (K : σ → σ → ℝ) (X : Finset σ) (v : List α) {κ D : ℝ}
    (h : ∀ j, ∑ x, counts A X (v ++ B j) x *
      |κ - ∑ y, counts A X (v ++ B j) y * K x y| ≤ D) :
    ∑ x, counts A X v x * |κ - ∑ y, counts A X v y * meanKernel A q B K x y| ≤ D := by
  refine le_trans ?_ (q.mean_le h)
  simp only [counts_pairing, DFA.evalFrom_of_append, meanKernel, q.mean_sum]
  apply Finset.sum_le_sum
  intro x _
  have ha := q.abs_mean_le (fun j => κ - ∑ y ∈ X,
    K (A.evalFrom (A.evalFrom x v) (B j)) (A.evalFrom (A.evalFrom y v) (B j)))
  simpa only [q.mean_sub, q.mean_const, q.mean_sum] using ha

variable {d : FiniteLaw Ω} {F : Cells Ω σ ι} {χ δ k H ε κ ρ : ℝ}

theorem counts_total (A : DFA α σ) (X : Finset σ) (v : List α) :
    ∑ y, counts A X v y = X.card := by
  simp only [counts, DFA.pushRow_sum, sum_setRow]

/-- All scalar inputs for the row bound and the average deficit. -/
structure KernelBudget (m n f : ℕ) (χ δ k H ε κ ρ : ℝ) : Prop where
  k_nonneg : 0 ≤ k
  cap_nonneg : 0 ≤ H
  upper : (k * (χ + δ) + H * ε) / χ ≤ κ
  deficit : m * κ - (2 * k * (m * (χ - δ)) - f * k^2) / χ ≤ n * ρ

/-- B8.2.24. The bounded-failure hypothesis may be applied separately
to every fixed command ending in one possible suffix. -/
theorem KernelBudget.mean_row
    (hb : KernelBudget X.card (Fintype.card σ) (Fintype.card ι) χ δ k H ε κ ρ)
    (hr : F.Retention d χ δ)
    (q : FiniteLaw Λ) (B : Λ → List α) (v : List α)
    (h : ∀ j, F.ReadCap d (counts A X (v ++ B j)) k H ε) (x : σ) :
    ∑ y, counts A X v y * meanKernel A q B (F.kernel d χ) x y ≤ κ := by
  rw [meanKernel_row]
  exact q.mean_le (fun j => ((h j).kernel_row hr hb.k_nonneg hb.cap_nonneg _).trans hb.upper)

/-- B8.2.25. The same data force saturation of the mean row bound. -/
theorem KernelBudget.mean_deficit
    (hb : KernelBudget X.card (Fintype.card σ) (Fintype.card ι) χ δ k H ε κ ρ)
    (hr : F.Retention d χ δ)
    (q : FiniteLaw Λ) (B : Λ → List α) (v : List α)
    (h : ∀ j, F.ReadCap d (counts A X (v ++ B j)) k H ε) :
    ∑ x, counts A X v x *
      |κ - ∑ y, counts A X v y * meanKernel A q B (F.kernel d χ) x y| ≤
      (Fintype.card σ : ℝ) * ρ := by
  apply meanKernel_deficit
  intro j
  have ha := (h j).kernel_deficit hr (counts_nonneg _ _ _) hb.k_nonneg hb.cap_nonneg hb.upper
  rw [counts_total] at ha
  exact ha.trans hb.deficit

/-- B8.2.26. Wordwise physical caps alone suffice to test the whole-map
comparison, including its failure event. -/
theorem meanKernel_always
    (hr : F.Retention d χ δ) (hH : 0 ≤ H)
    (q : FiniteLaw Λ) (B : Λ → List α) (v : List α)
    (h : ∀ j i t, F.read i t (counts A X (v ++ B j)) ≤ H) (x : σ) :
    ∑ y ∈ X, meanKernel A q B (F.kernel d χ) x (A.evalFrom y v) ≤ H / χ := by
  rw [← counts_pairing A X v (meanKernel A q B (F.kernel d χ) x), meanKernel_row]
  exact q.mean_le (fun j => Cells.kernel_row_always hr.pos hH (h j) _)

/-- B8.2.27. On a protected set the unshifted bound does not require
the retained chart to contain that set. -/
theorem meanKernel_protected
    (hr : F.Retention d χ δ) (hH : 0 ≤ H)
    (q : FiniteLaw Λ) (B : Λ → List α)
    (h : ∀ j i t, F.read i t (counts A X (B j)) ≤ H) (x : σ) :
    ∑ y ∈ X, meanKernel A q B (F.kernel d χ) x y ≤ H / χ := by
  simpa only [DFA.evalFrom_nil] using meanKernel_always hr hH q B [] h x

end Cerny
