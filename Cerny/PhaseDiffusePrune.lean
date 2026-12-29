module

public import Cerny.PhaseDiffuseGroups

/-!
# G16. Passing class size and diameter to the actual averaged relation

Classes with fewer than half their members left are removed entirely.
Their additional cost is bounded by the original omission.
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset

variable {n L : ℕ} {X V : Finset (Fin n)} {M P : Fin n → Fin n → ℝ}
    {t r : ℝ} {cl : Fin n → Fin n}

theorem prune (h : Grouped X cl M L r) (hv : V ⊆ X) :
    ∃ W ⊆ V, (X \ W).card ≤ 2 * (X \ V).card ∧
      ∀ x ∈ W, L ≤ 2 * (W.filter fun y => cl y = cl x).card := by
  let size := fun (Y : Finset (Fin n)) c => (Y.filter fun y => cl y = c).card
  let W := V.filter fun x => size X (cl x) ≤ 2 * size V (cl x)
  have hw : W ⊆ V := filter_subset _ _
  have he (c : Fin n) (hc : size X c ≤ 2 * size V c) : size W c = size V c := by
    unfold size
    congr 1
    ext y
    simp only [W, mem_filter]
    constructor
    · rintro ⟨⟨hy, _⟩, h⟩
      exact ⟨hy, h⟩
    rintro ⟨hy, h⟩
    exact ⟨⟨hy, h.symm ▸ hc⟩, h⟩
  have hq (c : Fin n) : 2 * size V c ≤ size X c + size W c := by
    by_cases hc : size X c ≤ 2 * size V c
    · have hs : size V c ≤ size X c := card_le_card (filter_subset_filter _ hv)
      rw [he c hc]
      omega
    omega
  refine ⟨W, hw, ?_, ?_⟩
  · have ht (Y : Finset (Fin n)) : ∑ c, size Y c = Y.card := by
      unfold size
      rw [sum_card_fiberwise_eq_card_filter Y univ cl]
      simp
    have hs := sum_le_sum (s := univ) fun i _ => hq i
    rw [← mul_sum, sum_add_distrib, ht, ht, ht] at hs
    rw [card_sdiff_of_subset (hw.trans hv), card_sdiff_of_subset hv]
    omega
  intro x hx
  have hh := (mem_filter.mp hx).2
  change L ≤ 2 * size W (cl x)
  rw [he _ hh]
  exact (h.large _ (hv (hw hx))).trans hh

def line (M P : Fin n → Fin n → ℝ) (x : Fin n) := ∑ y, |M x y - P x y|

theorem restore (h : Grouped X cl M L r) (ht : 0 < t)
    (hp : ∀ x y, P x y ≤ M x y) :
    ∃ W ⊆ X, ((X \ W).card : ℝ) * t ≤ 2 * (mass M - mass P) ∧
      (∀ x ∈ W, L ≤ 2 * (W.filter fun y => cl y = cl x).card) ∧
      ∀ x ∈ W, ∀ y ∈ W, cl x = cl y → rowDist P x y ≤ r + 2*t := by
  let V := X.filter fun x => line M P x ≤ t
  have hv : V ⊆ X := filter_subset _ _
  obtain ⟨W, hw, hcost, hl⟩ := prune h hv
  refine ⟨W, hw.trans hv, ?_, hl, ?_⟩
  · have he : ((X \ V).card : ℝ) * t ≤ mass M - mass P := by
      rw [← nsmul_eq_mul, ← sum_const]
      have hd (x : Fin n) : 0 ≤ line M P x := sum_nonneg fun _ _ => abs_nonneg _
      calc
        _ ≤ ∑ x ∈ X \ V, line M P x := by
          apply sum_le_sum
          intro x hx
          obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
          exact (lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hx, h⟩))).le
        _ ≤ ∑ x, line M P x :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hd x)
        _ = _ := by
          unfold line mass
          simp only [fun x y => abs_of_nonneg (sub_nonneg.mpr (hp x y)), sum_sub_distrib]
    have hc : ((X \ W).card:ℝ) ≤ 2 * ((X \ V).card:ℝ) := by exact_mod_cast hcost
    linarith only [he, mul_le_mul_of_nonneg_right hc ht.le]
  intro x hx y hy he
  have h₁ : line M P x ≤ t := (mem_filter.mp (hw hx)).2
  have h₂ : line M P y ≤ t := (mem_filter.mp (hw hy)).2
  have h₃ := h.close x (hv (hw hx)) y (hv (hw hy)) he
  calc
    _ ≤ rowDist M x y + line M P x + line M P y := by
      unfold rowDist line
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro z _
      linarith only [abs_sub_le (P x z) (M x z) (M y z), abs_sub_le (P x z) (M y z) (P y z),
        abs_sub_comm (P x z) (M x z)]
    _ ≤ _ := by linarith only [h₁,h₂,h₃]

end Cerny.Diffuse
