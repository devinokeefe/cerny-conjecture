module

public import Cerny.CorrectionRare
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Case B, §8.2. From a weighted pair test to a uniform row estimate

The discarded rows are chosen without using any of the shifted kernels.
The estimate applies to every admissible shift on the same retained set.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ Ω : Type*} [Fintype Ω] [Fintype σ] {β κ k ρ ξ H ε : ℝ}

omit [Fintype Ω] [Fintype σ] in
/-- B8.2.7. Compare one weight change, charging its loss either to a rare
contact or to the weighted comparison budget. -/
theorem contact_change {c z z' u : ℝ} (hc : 0 ≤ c) (hcap : c ≤ k)
    (hz : 0 ≤ z) (hz' : 0 ≤ z') (hu : 0 ≤ u) (hβ : 0 < β) :
    c * |z - z'| ≤ 2 * (c * (z * flag (u < β^2)) + (k / β^2) * (u * |z - z'|)) +
      (c * z' - c * z) := by
  have hb := sq_pos_of_pos hβ
  have hk := hc.trans hcap
  have hcharge := mul_nonneg (div_nonneg hk hb.le) (mul_nonneg hu (abs_nonneg (z - z')))
  have hrare := mul_nonneg hc (mul_nonneg hz (flag_nonneg (u < β^2)))
  rcases le_total z z' with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at *
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at *
    by_cases hra : u < β^2
    · rw [flag_of_true hra] at *
      linarith [mul_nonneg hc hz']
    · have hmul : k ≤ (k / β^2) * u := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hb]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt hra) hk
      have hx := mul_le_mul_of_nonneg_right (hcap.trans hmul) (sub_nonneg.mpr h)
      linarith

variable {p : FiniteLaw Ω} {c : Ω → σ → ℝ} {K K' : σ → σ → ℝ}

/-- B8.2.8. At a retained root, the comparison on weighted pairs controls
the entire row difference for any admissible new kernel. -/
theorem chart_row_comparison {Z : Finset σ} {i : Ω} {x : σ}
    (hc : ∀ y, 0 ≤ c i y) (hZ : ∀ y ∈ Z, 1 ≤ c i y)
    (hcap : ∀ y, c i y ≤ k) (hu : ∀ y, 0 ≤ pairMass p c x y)
    (hK : ∀ y, 0 ≤ K x y) (hK' : ∀ y, 0 ≤ K' x y)
    (hβ : 0 < β)
    (hrare : rareRow p c K β i x ≤ ξ)
    (hlo : κ - ρ ≤ ∑ y, c i y * K x y)
    (hhi : ∑ y, c i y * K' x y ≤ κ + H)
    (htest : ∑ y, pairMass p c x y * |K x y - K' x y| ≤ ε) :
    ∑ y ∈ Z, |K x y - K' x y| ≤ 2 * (ξ + (k / β^2) * ε) + (H + ρ) := by
  calc
    _ ≤ ∑ y ∈ Z, c i y * |K x y - K' x y| :=
      Finset.sum_le_sum (fun y hy => le_mul_of_one_le_left (abs_nonneg _) (hZ y hy))
    _ ≤ ∑ y, c i y * |K x y - K' x y| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z)
        (fun y _ _ => mul_nonneg (hc y) (abs_nonneg _))
    _ ≤ _ := by
      have he := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
        contact_change (hc y) (hcap y) (hK y) (hK' y) (hu y) hβ)
      refine he.trans ?_
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hf := mul_le_mul_of_nonneg_left htest
        (div_nonneg ((hc x).trans (hcap x)) (sq_nonneg β))
      unfold rareRow at hrare
      linarith


/-- B8.2.9. Remove large combined charges once. The test does not use a
shifted kernel and simultaneously controls all allowed shifts. -/
theorem stable_subchart [DecidableEq σ] {Z : Finset σ} {i : Ω}
    (hc : ∀ j y, 0 ≤ c j y) (hZ : ∀ y ∈ Z, 1 ≤ c i y)
    (hcap : ∀ y, c i y ≤ k)
    (hK : ∀ x y, 0 ≤ K x y) (hβ : 0 < β) (hξ : 0 ≤ ξ)
    (hrare : ∑ x, c i x * rareRow p c K β i x ≤
      (Fintype.card σ : ℝ) * (2 * β * κ))
    (hlo : ∑ x, c i x * |κ - ∑ y, c i y * K x y| ≤ (Fintype.card σ : ℝ) * ρ) :
    ∃ Z₀ : Finset σ, Z₀ ⊆ Z ∧
      (Z \ Z₀).card * ξ ≤ (Fintype.card σ : ℝ) * (2 * β * κ + ρ) ∧
      ∀ x ∈ Z₀, ∀ K' : σ → σ → ℝ, (∀ y, 0 ≤ K' x y) →
        (∑ y, c i y * K' x y ≤ κ + H) →
        (∑ y, pairMass p c x y * |K x y - K' x y| ≤ ε) →
        ∑ y ∈ Z, |K x y - K' x y| ≤ 2 * (ξ + (k / β^2) * ε) + (H + ξ) := by
  let f := fun x => rareRow p c K β i x + |κ - ∑ y, c i y * K x y|
  let Z₀ := Z.filter (fun x => f x ≤ ξ)
  have hn (x : σ) : 0 ≤ rareRow p c K β i x :=
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (hc i y) (mul_nonneg (hK x y) (flag_nonneg _))
  refine ⟨Z₀, Finset.filter_subset _ _, ?_, ?_⟩
  · calc
      _ = ∑ _x ∈ Z \ Z₀, ξ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Z \ Z₀, c i x * f x := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hz, hnz⟩ := Finset.mem_sdiff.mp hx
        have hfx : ξ ≤ f x :=
          le_of_not_gt (fun h => hnz (Finset.mem_filter.mpr ⟨hz, h.le⟩))
        exact hfx.trans (le_mul_of_one_le_left (hξ.trans hfx) (hZ _ hz))
      _ ≤ ∑ x, c i x * f x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => mul_nonneg (hc _ _) (add_nonneg (hn x) (abs_nonneg _)))
      _ ≤ _ := by
        simp only [f, mul_add, Finset.sum_add_distrib]
        exact add_le_add hrare hlo
  · intro x hx K' hk hhi htest
    have hfx := (Finset.mem_filter.mp hx).2
    unfold f at hfx
    apply chart_row_comparison (hc i) hZ hcap
      (fun y => p.mean_nonneg (fun j => mul_nonneg (hc j x) (hc j y)))
      (hK x) hk hβ _ _ hhi htest
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans hfx
    · have hd := (le_add_of_nonneg_left (hn x)).trans hfx
      linarith [(abs_le.mp hd).2]

end Cerny
