module

public import Cerny.CodeApprox
public import Cerny.CodeCells
public import Cerny.PhaseLeverage

/-!
# Case B, §§7.2–7.3. Simultaneous large-coordinate removal

For the family of cell errors, remove cells whose squared evaluation norm
times the squared error budget is large. This gives one set per draw for
the entire family of masks, without a determinant-maximizing basis.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

variable {σ ι Ω : Type*} [Fintype σ] [Fintype ι]

/-- B7.2.9. An ℓ¹ bound on the whole family in one subspace yields a
common exceptional set with size estimated by its dimension. -/
theorem Code.uniform_removal (V : Submodule ℝ (σ → ℝ)) (M : ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    ∃ I : Finset σ, I.card * θ^2 ≤ (finrank ℝ V : ℝ) * M^2 ∧
      ∀ b ∈ V, massAbs b ≤ M → ∀ x ∉ I, |b x| ≤ θ := by
  let L := (WithLp.linearEquiv 2 ℝ (σ → ℝ)).symm.toLinearMap
  obtain ⟨ℓ, hℓ, hs, hle⟩ := Phase.leverage_subspace (V.map L)
  let I := Finset.univ.filter fun x => θ^2 < ℓ x * M^2
  refine ⟨I, ?_, ?_⟩
  · calc
      _ = ∑ _x ∈ I, θ^2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ I, ℓ x * M^2 :=
        Finset.sum_le_sum fun _ h => (Finset.mem_filter.mp h).2.le
      _ ≤ ∑ x, ℓ x * M^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => mul_nonneg (hℓ _) (sq_nonneg _))
      _ ≤ _ := by
        rw [← Finset.sum_mul, hs]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Submodule.finrank_map_le _ _)) (sq_nonneg _)
  · intro b hb hm x hx
    have hth : ℓ x * M^2 ≤ θ^2 := le_of_not_gt (fun h =>
      hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hbx : (b x)^2 ≤ ℓ x * score b := hle ⟨L b, b, hb, rfl⟩ x
    have hsq := (score_le_massAbs_sq b).trans (pow_le_pow_left₀ (massAbs_nonneg b) hm 2)
    exact (sq_le_sq₀ (abs_nonneg _) hθ).mp (by
      rw [sq_abs]
      exact hbx.trans ((mul_le_mul_of_nonneg_left hsq (hℓ _)).trans hth))

namespace Cells

variable (F : Cells Ω σ ι)

/-- Simultaneous linear readings on all retained cells at one draw. -/
def readMap (i : Ω) : (σ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun b t := F.read i t b
  map_add' a b := by
    funext t
    simp only [read, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c b := by
    funext t
    simp only [read, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem readMap_apply (i : Ω) (a : σ → ℝ) (t : ι) :
    F.readMap i a t = F.read i t a := rfl

/-- Error from the target reading one. -/
def discrepancy (i : Ω) (a : σ → ℝ) : ι → ℝ := F.readMap i a - (fun _ => 1)

theorem discrepancy_le (i : Ω) (a b : σ → ℝ) :
    massAbs (F.discrepancy i a) ≤ massAbs (a - b) + massAbs (F.discrepancy i b) := by
  have heq : F.discrepancy i a = F.readMap i (a - b) + F.discrepancy i b := by
    rw [discrepancy, discrepancy, map_sub, sub_add_sub_cancel]
  rw [heq]
  exact (Code.massAbs_add_le _ _).trans (add_le_add (F.sum_abs_read_le i _) le_rfl)

/-- B7.2.10. Every retained cell outside one discarded set reads one
to tolerance θ on every one of the approximating rows. -/
theorem uniform_discrepancy (i : Ω) (V : Submodule ℝ (σ → ℝ)) (H : ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ I : Finset ι, I.card * θ^2 ≤ ((finrank ℝ V : ℝ) + 1) * H^2 ∧
      ∀ a ∈ V, massAbs (F.discrepancy i a) ≤ H →
        ∀ t ∉ I, |F.read i t a - 1| ≤ θ := by
  let u : ι → ℝ := fun _ => 1
  let W := V.map (F.readMap i) ⊔ Submodule.span ℝ {u}
  have hw : finrank ℝ W ≤ finrank ℝ V + 1 :=
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add (Submodule.finrank_map_le _ _) (Code.span_singleton_dim _))
  obtain ⟨I, hI, hgood⟩ := Code.uniform_removal W H hθ
  refine ⟨I, hI.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (sq_nonneg _)), ?_⟩
  intro a ha hb
  have hm : F.discrepancy i a ∈ W := by
    change F.readMap i a - u ∈ W
    rw [sub_eq_add_neg]
    exact Submodule.add_mem_sup ⟨_, ha, rfl⟩
      (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _))
  exact hgood _ hm hb

end Cells

end Cerny
