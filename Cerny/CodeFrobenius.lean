module

public import Cerny.CorrectionTransport

/-!
# Case B, §7.2. Finite rank reduction

Successively remove rank-one operators on inputs violating the desired
operator estimate. Each removal reduces the squared Frobenius norm by more
than the squared threshold. The construction needs no spectral theorem.
-/

@[expose] public section
noncomputable section

namespace Cerny.Code

open Module

variable {σ : Type*} [Fintype σ]

/-- Linear map on rows determined by a real matrix. -/
def act (D : σ → σ → ℝ) : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) where
  toFun b x := ∑ y, b y * D y x
  map_add' a b := by
    funext x
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

theorem act_apply (D : σ → σ → ℝ) (b : σ → ℝ) (x : σ) :
    act D b x = ∑ y, b y * D y x := rfl

/-- Squared Frobenius norm. -/
def energy (D : σ → σ → ℝ) : ℝ := ∑ y, score (D y)

theorem energy_nonneg (D : σ → σ → ℝ) : 0 ≤ energy D :=
  Finset.sum_nonneg fun _ _ => score_nonneg _

/-- Subtract the rank-one contribution b ↦ ⟨b,x⟩ y. -/
def remove (D : σ → σ → ℝ) (x y : σ → ℝ) (i : σ) : σ → ℝ :=
  D i - x i • y

theorem score_smul (c : ℝ) (y : σ → ℝ) : score (c • y) = c^2 * score y := by
  simp only [score, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- B7.2.1. Exact size of one deflation. -/
theorem energy_remove (D : σ → σ → ℝ) (x y : σ → ℝ)
    (h : act D x = score x • y) :
    energy (remove D x y) = energy D - score x * score y := by
  have hcross : ∑ i, ∑ j, (x i • y : σ → ℝ) j * D i j = score x * score y := by
    conv => rhs; rhs; unfold score
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (act D x j) * y j := by
        rw [act_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = _ := by rw [h, Pi.smul_apply, smul_eq_mul, sq, mul_assoc]
  have hdiag : ∑ i, (x i)^2 * score y = score x * score y := by
    rw [← Finset.sum_mul]; rfl
  simp only [energy, remove, score_sub, score_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hcross, hdiag]
  ring

/-- B7.2.2. Removing one term enlarges a common residual space by at most one. -/
theorem act_remove (D : σ → σ → ℝ) (x y b : σ → ℝ) :
    act D b - act (remove D x y) b = (∑ i, b i * x i) • y := by
  funext j
  simp only [Pi.sub_apply, act_apply, remove, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem span_singleton_dim (y : σ → ℝ) :
    finrank ℝ (Submodule.span ℝ ({y} : Set (σ → ℝ))) ≤ 1 := by
  by_cases hy : y = 0
  · rw [Submodule.span_singleton_eq_bot.mpr hy, finrank_bot]; exact Nat.zero_le _
  · exact (finrank_span_singleton hy).le

/-- B7.2.3. If the squared operator estimate fails, a rank-one term
removes strictly more than θ in squared Frobenius energy. -/
theorem exists_removal {D : σ → σ → ℝ} {θ : ℝ}
    (hfail : ¬∀ b, score (act D b) ≤ θ * score b) :
    ∃ x y, energy (remove D x y) + θ < energy D := by
  obtain ⟨x, hx⟩ := not_forall.mp hfail
  have hpos : 0 < score x := by
    by_contra hn
    have he := zero_of_score_nonpos (le_of_not_gt hn)
    subst x
    simp [score] at hx
  let y : σ → ℝ := (score x)⁻¹ • act D x
  have h : act D x = score x • y := by
    unfold y
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hy : θ < score x * score y := by
    have hlt := lt_of_not_ge hx
    rw [h, score_smul] at hlt
    apply lt_of_mul_lt_mul_right _ hpos.le
    exact hlt.trans_eq (by ring)
  exact ⟨x, y, by rw [energy_remove D x y h]; linarith⟩

/-- B7.2.4. Explicit truncation at squared operator threshold θ.
The strong and weak parts are represented by a subspace and an operator. -/
theorem exists_truncation (D : σ → σ → ℝ) (θ : ℝ) {m : ℕ}
    (hθ : 0 ≤ θ) (hD : energy D ≤ (m : ℝ) * θ) :
    ∃ (W : Submodule ℝ (σ → ℝ)) (E : σ → σ → ℝ),
      finrank ℝ W ≤ m ∧ (∀ b, act D b - act E b ∈ W) ∧
      ∀ b, score (act E b) ≤ θ * score b := by
  induction m generalizing D with
  | zero =>
    refine ⟨⊥, D, by simp, fun _ => by simp, ?_⟩
    by_contra hn
    obtain ⟨x, y, hlt⟩ := exists_removal hn
    simp only [Nat.cast_zero, zero_mul] at hD
    linarith [energy_nonneg (remove D x y)]
  | succ m ih =>
    by_cases ht : ∀ b, score (act D b) ≤ θ * score b
    · exact ⟨⊥, D, by simp, fun _ => by simp, ht⟩
    obtain ⟨x, y, hlt⟩ := exists_removal ht
    have hsub : energy (remove D x y) ≤ (m : ℝ) * θ := by
      rw [Nat.cast_succ] at hD
      linarith
    obtain ⟨W, E, hw, he, hnorm⟩ := ih _ hsub
    refine ⟨W ⊔ Submodule.span ℝ {y}, E, ?_, ?_, hnorm⟩
    · exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (Nat.add_le_add hw (span_singleton_dim y))
    · intro b
      have heq : act D b - act E b =
          (act (remove D x y) b - act E b) + (act D b - act (remove D x y) b) := by
        rw [add_comm, sub_add_sub_cancel]
      rw [heq, act_remove]
      exact Submodule.add_mem_sup (he b)
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

end Cerny.Code
