module

public import Cerny.PhaseSupply
public import Cerny.RecordsLaw

/-!
# B.3.5. Averaging the disjoint lists

Each nonzero entry of a noise column is 1/M. Its squared norm is bounded
by N/M if every terminal fibre contains at most N candidates.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Lists

open Finset

variable {α Q : Type*} [DecidableEq Q] {A : DFA α Q}
    {T Y : Finset Q} {J N M : ℕ} {u : List α} {P : List α → Prop}

def average (hm : 0 < M) : FiniteLaw (Fin M) :=
  FiniteLaw.uniformOn univ ⟨⟨0,hm⟩,mem_univ _⟩

lemma mean_of_average (hm : 0 < M) (f : Fin M → ℝ) :
    (average hm).mean f = (M : ℝ)⁻¹ * ∑ i, f i := by
  have h : (univ : Finset (Fin M)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  exact (FiniteLaw.mean_uniformOn _ h f).trans (by rw [card_univ, Fintype.card_fin])

omit [DecidableEq Q] in
lemma sum_mem_flags [Fintype Q] (S : Finset Q) :
    ∑ y, flag (y ∈ S) = (S.card : ℝ) := by
  rw [← sum_subset (subset_univ S) (f := fun y => flag (y ∈ S))
    (fun y _ hy => flag_of_false hy)]
  simpa using sum_congr (s₁ := S) rfl (fun y hy => flag_of_true hy)

namespace Batch

variable (X : Batch A T Y u P J M) (hm : 0 < M)

def noise (x y : Q) := (average hm).prob (fun i => y ∈ X.rivalsAt i x)

theorem noise_sq {x : Q} (hx : x ∈ T) (y : Q) :
    X.noise hm x y ^ 2 = (M : ℝ)⁻¹ * X.noise hm x y := by
  rw [noise, FiniteLaw.prob, mean_of_average]
  by_cases hy : ∃ i, y ∈ X.rivalsAt i x
  · obtain ⟨i,hi⟩ := hy
    rw [sum_eq_single_of_mem i (mem_univ _), flag_of_true hi, mul_one, sq]
    exact fun l _ hl => flag_of_false
      (disjoint_left.mp (X.disjoint x hx i l hl.symm) hi)
  · have he (i : Fin M) : flag (y ∈ X.rivalsAt i x) = 0 :=
      flag_of_false fun hi => hy ⟨i,hi⟩
    simp [he]

/-- B.3.5.3. Pointwise disjointness and the support-size bound suffice
for the estimate used in the sampling argument. -/
theorem energy [Fintype Q]
    (hcap : ∀ v : List α, v.length ≤ J → ∀ y, (A.hits Y (v ++ u) {y}).card ≤ N)
    {x : Q} (hx : x ∈ T) :
    ∑ y, X.noise hm x y ^ 2 ≤ (N : ℝ) / M := by
  have hs : ∑ y, X.noise hm x y ≤ (N : ℝ) := by
    simp only [noise, FiniteLaw.prob]
    rw [← FiniteLaw.mean_sum]
    apply FiniteLaw.mean_le
    intro i
    rw [sum_mem_flags]
    exact Nat.cast_le.mpr (card_erase_le.trans (hcap _ (X.len i) _))
  simp_rw [X.noise_sq hm hx, ← mul_sum, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- On the candidate set, the averaged terminal indicator is the desired
point indicator plus the noise column. -/
theorem split (x : Q) {y : Q} (hy : y ∈ Y) :
    (average hm).prob (fun i => A.evalFrom y (X.G i ++ u) = A.evalFrom x (X.G i ++ u)) =
      flag (y = x) + X.noise hm x y := by
  have he (i : Fin M) :
      flag (A.evalFrom y (X.G i ++ u) = A.evalFrom x (X.G i ++ u)) =
        flag (y = x) + flag (y ∈ X.rivalsAt i x) := by
    by_cases h : y = x
    · subst y
      simp [rivalsAt]
    · simp [rivalsAt, hy, h]
  simp only [FiniteLaw.prob, noise, he, FiniteLaw.mean_add, FiniteLaw.mean_const]

end Batch

end Cerny.Phase.Lists
