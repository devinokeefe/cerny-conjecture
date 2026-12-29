module

public import Cerny.CorrectionScore
public import Cerny.FiniteLaw

/-!
# Case B, §8.3. Reading a common correction from an averaged kernel

The same law of B is used in every inequality. The triangle estimate has
no loss in the number of states, since the input is an indicator.
-/

@[expose] public section

noncomputable section

namespace Cerny

universe u v r
variable {α : Type u} {σ : Type v} {Ω : Type r} [Fintype σ]

/-- Linear readout with the diagonal term subtracted. -/
def measurement (K : σ → σ → ℝ) (x : σ) (a : σ → ℝ) : ℝ :=
  (∑ y, a y * K x y) - K x x

/-- An indicator relaxation supported on the prescribed set of states. -/
structure UnitRowOn (a : σ → ℝ) (Z : Finset σ) : Prop where
  nonneg : ∀ x, 0 ≤ a x
  le_one : ∀ x, a x ≤ 1
  outside : ∀ x, x ∉ Z → a x = 0

variable [DecidableEq σ]

/-- B8.3.9. The diagonal subtraction lowers one input entry by one. -/
theorem measurement_eq (K : σ → σ → ℝ) (x : σ) (a : σ → ℝ) :
    measurement K x a = ∑ y, (a y - (Pi.single x 1 : σ → ℝ) y) * K x y := by
  simp only [sub_mul, Finset.sum_sub_distrib, measurement]
  congr 1
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

/-- B8.3.10. An ℓ¹ row estimate controls every indicator reading simultaneously. -/
theorem measurement_diff {a : σ → ℝ} {Z : Finset σ} (ha : UnitRowOn a Z)
    {x : σ} (hx : x ∈ Z) (K K' : σ → σ → ℝ) :
    |measurement K x a - measurement K' x a| ≤ ∑ y ∈ Z, |K x y - K' x y| := by
  rw [measurement_eq, measurement_eq, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rw [← Finset.sum_subset (Finset.subset_univ Z) (fun y _ hy => by
      have hyx : y ≠ x := fun h => hy (h.symm ▸ hx)
      simp [ha.outside y hy, hyx])]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have hb : |a y - (Pi.single x 1 : σ → ℝ) y| ≤ 1 := by
    rw [Pi.single_apply]
    split <;> rw [abs_le] <;> constructor <;> linarith [ha.le_one y, ha.nonneg y]
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hb

variable [Fintype Ω]

/-- Average kernel after the random suffix. -/
def meanKernel (A : DFA α σ) (p : FiniteLaw Ω) (B : Ω → List α) (K : σ → σ → ℝ)
    (x y : σ) : ℝ := p.mean (fun i => K (A.evalFrom x (B i)) (A.evalFrom y (B i)))

/-- B8.3.11. The mean shifted readout is the readout of the shifted mean kernel. -/
theorem mean_measurement (A : DFA α σ) (p : FiniteLaw Ω) (B : Ω → List α)
    (K : σ → σ → ℝ) (a : σ → ℝ) (x : σ) (u : List α) :
    (p.mean fun i => measurement K (A.evalFrom x (u ++ B i))
      (A.pushRow (u ++ B i) a)) =
    measurement (fun y z => meanKernel A p B K (A.evalFrom y u) (A.evalFrom z u)) x a := by
  simp only [measurement, DFA.pushRow_pairing, DFA.evalFrom_of_append, meanKernel]
  rw [p.mean_sub, p.mean_sum]
  simp only [p.mul_mean]

/-- B8.3.12. Equations (10) and (11), with a separate cost for fixing the
unshifted mask and a common mean suffix independent of u. -/
theorem shifted_readout (A : DFA α σ) (p : FiniteLaw Ω) (B : Ω → List α)
    (K : σ → σ → ℝ) {a : σ → ℝ} {Z : Finset σ} (ha : UnitRowOn a Z)
    {x : σ} (hx : x ∈ Z) (u : List α) (f : List α → Ω → σ → ℝ)
    (e ρ η β : ℝ)
    (hshift : (∑ y ∈ Z, |meanKernel A p B K x y -
      meanKernel A p B K (A.evalFrom x u) (A.evalFrom y u)|) ≤ ρ)
    (hread : ∀ w : List α, w.length ≤ u.length →
      |(p.mean fun i => f w i (A.evalFrom x (w ++ B i))) -
       (p.mean fun i => measurement K (A.evalFrom x (w ++ B i))
        (A.pushRow (w ++ B i) a))| ≤ η)
    (hbase : |(p.mean fun i => f [] i (A.evalFrom x (B i))) - e| ≤ β) :
    |(p.mean fun i => f u i (A.evalFrom x (u ++ B i))) - e| ≤ (η + ρ) + (η + β) := by
  have h₁ := hread u le_rfl
  have h₀ := hread [] (Nat.zero_le _)
  rw [mean_measurement] at h₁ h₀
  simp only [List.nil_append, DFA.evalFrom_nil] at h₀
  have hk := (measurement_diff ha hx (meanKernel A p B K)
    (fun y z => meanKernel A p B K (A.evalFrom y u) (A.evalFrom z u))).trans hshift
  rw [abs_sub_comm] at hk h₀
  apply (abs_sub_le _ (measurement (meanKernel A p B K) x a) _).trans
  exact add_le_add ((abs_sub_le _ _ _).trans (add_le_add h₁ hk))
    ((abs_sub_le _ _ _).trans (add_le_add h₀ hbase))

omit [Fintype σ] in
/-- B8.3.13. Nonnegative kernels with a diagonal floor detect actual collisions. -/
theorem collision_le_meanKernel (A : DFA α σ) (p : FiniteLaw Ω)
    (B : Ω → List α) (K : σ → σ → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hdiag : ∀ x, 1 ≤ 2 * K x x) (u : List α) (x y : σ) :
    collision A p.wt (fun i => u ++ B i) x y ≤
    2 * meanKernel A p B K (A.evalFrom x u) (A.evalFrom y u) := by
  simp only [collision, meanKernel, FiniteLaw.mean, Finset.mul_sum, DFA.evalFrom_of_append]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  split
  · rename_i hi
    rw [hi]
    exact le_mul_of_one_le_right (p.nonneg _) (hdiag _)
  · exact mul_nonneg (p.nonneg _) (mul_nonneg (by norm_num) (hK _ _))


end Cerny
