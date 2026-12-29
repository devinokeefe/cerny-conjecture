module

public import Cerny.CorrectionCarrier
public import Cerny.RecordsLaw
public import Mathlib.Data.Fintype.Pi

/-!
# Case B, §8.2. Comparing the two whole-map laws

A direct sum against the absolute difference of the two laws suffices in
place of a coupling. Only attainable transformations enter the norm bound.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ α Ω Λ Ξ T : Type*} [Fintype T] [Fintype Ω] [Fintype Λ] [Fintype Ξ]

/-- B8.2.11. Test a pair of finite laws against a common vector of
nonnegative functions. This uses the full ℓ¹ distance. -/
theorem vector_law_comparison (d e : FiniteLaw T) (X : Finset σ)
    (f : T → σ → ℝ) {H : ℝ}
    (hf : ∀ t x, 0 ≤ f t x)
    (hbound : ∀ t, d.wt t ≠ e.wt t → ∑ x ∈ X, f t x ≤ H) :
    ∑ x ∈ X, |(d.mean fun t => f t x) - (e.mean fun t => f t x)| ≤
      (∑ t, |d.wt t - e.wt t|) * H := by
  simp only [FiniteLaw.mean, ← Finset.sum_sub_distrib, ← sub_mul]
  calc
    _ ≤ ∑ x ∈ X, ∑ t, |(d.wt t - e.wt t) * f t x| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro t _
      simp only [abs_mul, fun x => abs_of_nonneg (hf t x), ← Finset.mul_sum]
      by_cases he : d.wt t = e.wt t
      · simp [he]
      · exact mul_le_mul_of_nonneg_left (hbound t he) (abs_nonneg _)

theorem transport_wt_zero_of_not_realized (d : FiniteLaw Ω)
    (g : Ω → T) (t : T) (h : ∀ i, g i ≠ t) :
    (d.transport g).wt t = 0 := by
  simp only [FiniteLaw.wt_transport, fun i => flag_of_false (h i), FiniteLaw.mean_const]

theorem transport_disagreement (d : FiniteLaw Ω) (e : FiniteLaw Λ)
    (g : Ω → T) (g' : Λ → T) (t : T)
    (h : (d.transport g).wt t ≠ (e.transport g').wt t) :
    (∃ i, g i = t) ∨ ∃ j, g' j = t := by
  by_contra hn
  have hl := transport_wt_zero_of_not_realized d g t (fun i hi => hn (.inl ⟨i, hi⟩))
  have hr := transport_wt_zero_of_not_realized e g' t (fun j hj => hn (.inr ⟨j, hj⟩))
  exact h (hl.trans hr.symm)

variable [Fintype σ] [DecidableEq σ] {A : DFA α σ}

/-- ℓ¹ distance of the two whole-map laws. The insertion is made on the
left of G after the fixed prefix h. -/
def insertionDistance (A : DFA α σ) (d : FiniteLaw Ω) (G : Ω → List α)
    (h u : List α) : ℝ :=
  ∑ t : σ → σ,
    |(d.transport (fun i x => A.evalFrom x (h ++ G i))).wt t -
     (d.transport (fun i x => A.evalFrom x (h ++ u ++ G i))).wt t|

theorem insertionDistance_nonneg (A : DFA α σ) (d : FiniteLaw Ω)
    (G : Ω → List α) (h u : List α) :
    0 ≤ insertionDistance A d G h u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- B8.2.12. At one input the cost of the comparison is the row bound
times the ℓ¹ distance of the two whole-map laws. -/
theorem whole_map_compare (A : DFA α σ) (d : FiniteLaw Ω)
    (G : Ω → List α) (h u : List α) (X : Finset σ) (x : σ)
    {H : ℝ} {K : σ → σ → ℝ} (hK : ∀ x y, 0 ≤ K x y)
    (hleft : ∀ i z, ∑ y ∈ X, K z (A.evalFrom y (h ++ G i)) ≤ H)
    (hright : ∀ i z, ∑ y ∈ X, K z (A.evalFrom y (h ++ u ++ G i)) ≤ H) :
    ∑ y ∈ X, |meanKernel A d G K (A.evalFrom x h) (A.evalFrom y h) -
      meanKernel A d G K (A.evalFrom (A.evalFrom x h) u) (A.evalFrom (A.evalFrom y h) u)| ≤
      insertionDistance A d G h u * H := by
  let g := fun i y => A.evalFrom y (h ++ G i)
  let g' := fun i y => A.evalFrom y (h ++ u ++ G i)
  let f := fun (t : σ → σ) y => K (t x) (t y)
  have htest (t : σ → σ) (ht : (d.transport g).wt t ≠ (d.transport g').wt t) :
      ∑ y ∈ X, f t y ≤ H := by
    rcases transport_disagreement d d g g' t ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hleft i (g i x)
    · exact hright i (g' i x)
  have hw := vector_law_comparison (d.transport g) (d.transport g') X f
    (fun _ _ => hK _ _) htest
  simp only [FiniteLaw.mean_transport] at hw
  simpa only [meanKernel, insertionDistance, f, g, g', DFA.evalFrom_of_append] using hw

theorem counts_zero_outside {X : Finset σ} {x : σ} {w : List α}
    (h : x ∉ A.act X w) : counts A X w x = 0 := by
  exact support_subset_iff.mp
    (pushRow_support (A := A) w (show rowSupport (setRow X) ⊆ X by simp)) x h

/-- B8.2.13. Lift the whole-map estimate to output multiplicities.
A row absent from the chart contributes zero. -/
theorem counts_map_compare (A : DFA α σ) (d : FiniteLaw Ω)
    (G : Ω → List α) (h u : List α) (X : Finset σ) (x : σ)
    {H k : ℝ} {K : σ → σ → ℝ} (hK : ∀ x y, 0 ≤ K x y) (hH : 0 ≤ H)
    (hcap : counts A X h x ≤ k)
    (hleft : ∀ i z, ∑ y ∈ X, K z (A.evalFrom y (h ++ G i)) ≤ H)
    (hright : ∀ i z, ∑ y ∈ X, K z (A.evalFrom y (h ++ u ++ G i)) ≤ H) :
    ∑ y, counts A X h x * counts A X h y *
      |meanKernel A d G K x y - meanKernel A d G K (A.evalFrom x u) (A.evalFrom y u)| ≤
      k * (insertionDistance A d G h u * H) := by
  simp only [mul_assoc, ← Finset.mul_sum]
  have htv := mul_nonneg (insertionDistance_nonneg A d G h u) hH
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcap htv)
  by_cases hx : x ∈ A.act X h
  · obtain ⟨z, _, rfl⟩ := A.mem_act.mp hx
    apply mul_le_mul_of_nonneg_left _ (counts_nonneg _ _ _ _)
    rw [counts_pairing]
    exact whole_map_compare A d G h u X z hK hleft hright
  · simp only [counts_zero_outside hx, zero_mul, le_refl]

/-- B8.2.14. The averaged insertion inequality gives the weighted test on
every pair of coordinates. The same map laws are used for all coordinates. -/
theorem pairMass_comparison (A : DFA α σ)
    (p : FiniteLaw Ξ) (h : Ξ → List α) (d : FiniteLaw Ω)
    (G : Ω → List α) (u : List α) (X : Finset σ) (x : σ)
    {H k δ : ℝ} {K : σ → σ → ℝ} (hK : ∀ x y, 0 ≤ K x y)
    (hH : 0 ≤ H) (hk : 0 ≤ k)
    (hcap : ∀ i, counts A X (h i) x ≤ k)
    (hleft : ∀ i j z, ∑ y ∈ X, K z (A.evalFrom y (h i ++ G j)) ≤ H)
    (hright : ∀ i j z, ∑ y ∈ X, K z (A.evalFrom y (h i ++ u ++ G j)) ≤ H)
    (hsmall : (p.mean fun i => insertionDistance A d G (h i) u) ≤ δ) :
    ∑ y, pairMass p (fun i => counts A X (h i)) x y *
      |meanKernel A d G K x y - meanKernel A d G K (A.evalFrom x u) (A.evalFrom y u)| ≤
      k * (δ * H) := by
  have ht := p.mean_mono (fun i =>
    counts_map_compare A d G (h i) u X x hK hH (hcap i) (hleft i) (hright i))
  rw [p.mul_mean, p.mean_mul, p.mean_sum] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall hH) hk)
  simpa only [pairMass, p.mean_mul] using ht

omit [Fintype σ] [DecidableEq σ] in
/-- Averaging in two independent stages agrees with the product law. -/
theorem meanKernel_prod (A : DFA α σ) (d : FiniteLaw Ω) (e : FiniteLaw Λ)
    (G : Ω → List α) (C : Λ → List α) (K : σ → σ → ℝ) :
    meanKernel A (d.prod e) (fun ij => G ij.1 ++ C ij.2) K =
    meanKernel A d G (meanKernel A e C K) := by
  funext x y
  simp only [meanKernel, FiniteLaw.mean_prod, DFA.evalFrom_of_append]

omit [Fintype σ] [DecidableEq σ] in
theorem AtomBound.prepend (A : DFA α σ) (d : FiniteLaw Ω) (e : FiniteLaw Λ)
    (G : Ω → List α) (C : Λ → List α) {a : ℝ}
    (h : AtomBound e (fun j x => A.evalFrom x (C j)) a) :
    AtomBound (d.prod e) (fun ij x => A.evalFrom x (G ij.1 ++ C ij.2)) a := by
  intro x y
  simp only [FiniteLaw.prob, FiniteLaw.mean_prod, DFA.evalFrom_of_append]
  exact d.mean_le (fun i => h (A.evalFrom x (G i)) y)

end Cerny
