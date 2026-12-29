module

public import Cerny.CorrectionSelect

/-!
# Case B, §§8.1 and 8.3. From a history code to one fixed row

All budgets in this file are natural numbers. The code is available through T.
A protected input is used through T plus the length of one intermediate word.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

variable {σ α Ω Λ : Type*} [Fintype σ] [DecidableEq σ]
    {A : DFA α σ} {X Y R Z₀ : Finset σ} {v : List α}

/-- The real indicator of a finite set of states. -/
def setRow (X : Finset σ) (x : σ) : ℝ := if x ∈ X then 1 else 0

@[simp] theorem rowSupport_setRow (X : Finset σ) : rowSupport (setRow X) = X := by
  ext x
  simp [mem_rowSupport, setRow]

theorem sum_setRow_mul (X : Finset σ) (f : σ → ℝ) :
    (∑ x, setRow X x * f x) = ∑ x ∈ X, f x := by
  simp [setRow, ite_mul]

@[simp] theorem sum_setRow (X : Finset σ) : (∑ x, setRow X x) = X.card := by
  simpa using sum_setRow_mul X (fun _ => 1)

omit [Fintype σ] in
theorem setRow_integral (X : Finset σ) : IntegralRow (setRow X) := by
  intro x
  by_cases h : x ∈ X
  · exact ⟨1, by simp [setRow, h]⟩
  · exact ⟨0, by simp [setRow, h]⟩

omit [Fintype σ] in
theorem setRow_unit (X : Finset σ) : UnitRowOn (setRow X) X := by
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · unfold setRow; split <;> simp
  · unfold setRow; split <;> simp
  · simp [setRow, hx]

/-- B8.3.21. On an injective history the pushed indicator is an indicator. -/
theorem push_setRow_of_inj
    (h : Set.InjOn (fun x => A.evalFrom x v) ↑R) :
    A.pushRow v (setRow R) = setRow (A.act R v) := by
  have hs : rowSupport (setRow R) ⊆ R := by simp
  funext y
  by_cases hy : y ∈ A.act R v
  · obtain ⟨x, hx, rfl⟩ := A.mem_act.mp hy
    have hu : UniqueOrigin R (fun x => A.evalFrom x v) x :=
      fun _ hz he => h hz hx he
    rw [pushRow_at_unique hs hu]
    simp [setRow, hx, hy]
  · rw [support_subset_iff.mp (pushRow_support (A := A) v hs) y hy]
    simp [setRow, hy]

/-- B8.3.22. The retained row is supported on Xv, and protection ensures
all coefficients lie in [0,1]. -/
theorem History.unit_append {S : σ → ℝ} {T : ℕ}
    (h : History A (setRow R) X T S) (hp : A.Protected R (T + v.length)) :
    UnitRowOn (A.pushRow v S) (A.act X v) := by
  have hs := support_subset_iff.mp (pushRow_support (A := A) v h.support)
  obtain ⟨w, hw, rfl⟩ := h.witness
  have hu := setRow_unit (A.act R (w ++ v))
  have he : A.pushRow v (A.pushRow w (setRow R)) = setRow (A.act R (w ++ v)) := by
    rw [← DFA.pushRow_append]
    exact push_setRow_of_inj (hp _ (by rw [List.length_append]; omega))
  exact ⟨by rw [he]; exact hu.nonneg, by rw [he]; exact hu.le_one, hs⟩

variable [Fintype Ω] [Fintype Λ]
    {M D T L : ℕ} {err : (σ → ℝ) → σ → ℝ} {V : Submodule ℝ (σ → ℝ)}
    {p : FiniteLaw Ω} {C : Ω → List α} {a δ τ : ℝ} {I : Ω → Finset σ}

/-- B8.3.23. The time, rank, and sampling conditions needed to fix the same
row for all words of length strictly below the state count. -/
theorem history_fixed_pair
    (hcode : IntegralCode X (History A (setRow R) X T) M err V)
    (hp : PreparedReturn A X Y (History A (setRow R) X T) err p C δ I)
    (hpC : AtomBound p (fun i x => A.evalFrom x (C i)) a)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (q : FiniteLaw Λ) (B : Λ → List α) (v : List α)
    (hinit : ∃ S, History A (setRow R) X L S)
    (hbudget : (M^2 + 2) * L ≤ T) (hprot : A.Protected R (T + v.length))
    (hC : ∀ i, (C i).length ≤ L ∧ A.act X (C i) ⊆ X)
    (hB : ∀ j, A.fullImage (B j) ⊆ X)
    (hlen : ∀ i j, (C i).length + v.length + Fintype.card σ + (B j).length ≤ L)
    (hl : ∀ j, X.card - (A.act X (v ++ B j)).card ≤ D)
    (hv : X.card - (A.act X v).card ≤ D)
    (hgap : SelectionGap M ((X \ Y).card + (2 * D + (A.act X v \ Z₀).card))
      (transportCost D (finrank ℝ V) M + (X \ Y).card) a δ τ) :
    ∃ b e, UnitRowOn b (A.act X v) ∧ (∑ x, b x) = R.card ∧
      FixedCorrection A Y Z₀ (History A (setRow R) X T) err q B M τ b e := by
  have hc := hcode.restrict Y
  obtain ⟨S, hs, hmax⟩ := exists_maximal_history _ hinit hbudget
    (fun U hu => ⟨hc.integral U hu, hc.mass U hu⟩)
  have hfirst := fun i => hmax (C i) (hC i).1 (hC i).2
  have hlast (w : List α) (j : Λ) : A.act X (w ++ B j) ⊆ X :=
    (A.act_subset_fullImage _ _).trans ((A.fullImage_append_subset _ _).trans (hB j))
  have hall (i : Ω) (u : List α) (hu : u.length < Fintype.card σ) (j : Λ) :=
    hmax (C i ++ v ++ (u ++ B j))
      (by simp only [List.length_append]; have := hlen i j; omega)
      (by rw [← List.append_assoc]; exact hlast _ j)
  simp only [DFA.pushRow_append] at hall
  obtain ⟨i, e, he⟩ := exists_fixed_correction hcode hp hpC ha hδ hτ q B v
    (hlast v) hl hv hgap S hs hfirst (fun i u hu j => by
      rw [DFA.pushRow_append]; exact hall i u hu j)
  refine ⟨_, e, (hfirst i).1.unit_append hprot, ?_, he⟩
  rw [DFA.pushRow_sum, DFA.pushRow_sum, hs.sum, sum_setRow]

end Cerny
