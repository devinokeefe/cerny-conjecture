module

public import Cerny.ModelBlocks

/-!
# Common linear model (56). Exact bounds after a small deletion

Price the dimension of the subspace supported on a deleted set.
Comparing the maximum with larger deleted sets removes the
additive term in the support bound on every projected subspace.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Finset Four Module

variable {n : ℕ}

def mask (S : Finset (Fin n)) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun b x := if x ∈ S then b x else 0
  map_add' b b' := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  map_smul' c b := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]

@[simp] theorem mask_apply (S : Finset (Fin n)) (b : Fin n → ℚ) (x : Fin n) :
    mask S b x = if x ∈ S then b x else 0 := rfl

theorem carrier_mask (U : Submodule ℚ (Fin n → ℚ)) (S : Finset (Fin n)) :
    carrier (U.map (mask S)) ⊆ S := by
  apply carrier_sub.mpr
  rintro _ ⟨b,_,rfl⟩
  exact supp_sub.mpr fun x hx => by simp [hx]

theorem finrank_mask (U : Submodule ℚ (Fin n → ℚ)) (S : Finset (Fin n)) :
    finrank ℚ (U.map (mask S)) = projRank U S := by
  have hk : U ⊓ LinearMap.ker (mask S) = spaceOn U Sᶜ := by
    ext b
    rw [Submodule.mem_inf,LinearMap.mem_ker,mem_spaceOn,supp_sub]
    apply and_congr_right
    intro _
    constructor
    · intro hb x hx
      have hx' : x ∈ S := by simpa using hx
      simpa only [mask_apply,ite_eq_left hx',Pi.zero_apply] using congrFun hb x
    · intro hb
      funext x
      rw [mask_apply]
      split
      · rename_i hx
        exact hb x (by simpa using hx)
      · rfl
  have he := rank_map_kernel U (mask S)
  rw [hk] at he
  exact Nat.add_right_cancel (he.trans (projRank_add U S).symm)

private theorem trim_rank {U : Submodule ℚ (Fin n → ℚ)}
    {Y : Finset (Fin n)} (h : carrier U ⊆ Y) (D T : Finset (Fin n)) :
    finrank ℚ (spaceOn (U.map (mask (Y \ D))) T) + finrank ℚ (spaceOn U D) ≤
      finrank ℚ (spaceOn U (D ∪ (T ∩ Y))) := by
  let P := spaceOn U (D ∪ (T ∩ Y))
  have h₁ : spaceOn (U.map (mask (Y \ D))) T ≤ P.map (mask (Y \ D)) := by
    intro b hb
    obtain ⟨⟨a,ha,rfl⟩,ht⟩ := mem_spaceOn.mp hb
    refine ⟨a,mem_spaceOn.mpr ⟨ha, ?_⟩,rfl⟩
    intro x hx
    have hy := h (supp_carrier ha hx)
    by_cases hd : x ∈ D
    · exact mem_union_left _ hd
    have hv : x ∈ supp (mask (Y \ D) a) := by
      have hg : x ∈ Y \ D := mem_sdiff.mpr ⟨hy,hd⟩
      simpa only [mem_supp, mask_apply, ite_eq_left hg] using hx
    exact mem_union_right _ (mem_inter.mpr ⟨ht hv,hy⟩)
  have h₂ : spaceOn U D ≤ P ⊓ LinearMap.ker (mask (Y \ D)) := by
    apply le_inf (spaceOn_mono U subset_union_left)
    intro b hb
    apply LinearMap.mem_ker.mpr
    funext x
    rw [mask_apply]
    split
    · rename_i hx
      exact supp_sub.mp (mem_spaceOn.mp hb).2 x (mem_sdiff.mp hx).2
    · rfl
  exact (add_le_add (Submodule.finrank_mono h₁) (Submodule.finrank_mono h₂)).trans_eq
    (rank_map_kernel P (mask (Y \ D)))

theorem trim {U : Submodule ℚ (Fin n → ℚ)} {Y : Finset (Fin n)} {c e : ℝ}
    (h : carrier U ⊆ Y) (hc : 0 < c)
    (hd : ∀ S : Finset (Fin n), (finrank ℚ (spaceOn U S) : ℝ) ≤ c*(S.card+e)) :
    ∃ S ⊆ Y, ((Y \ S).card:ℝ) ≤ e ∧
      ∀ T : Finset (Fin n), (finrank ℚ (spaceOn (U.map (mask S)) T):ℝ) ≤ 2*c*T.card := by
  let φ (D : Finset (Fin n)) : ℝ := finrank ℚ (spaceOn U D) - 2*c*D.card
  have hne : Y.powerset.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨D,hD,hmax⟩ := exists_max_image Y.powerset φ hne
  have hsub := mem_powerset.mp hD
  have h₀ : (D.card:ℝ) ≤ e := by
    have he := hmax ∅ (mem_powerset.mpr (empty_subset _))
    simp only [φ,card_empty,Nat.cast_zero,mul_zero,sub_zero] at he
    apply le_of_mul_le_mul_left _ hc
    linarith only [hd D,he,Nat.cast_nonneg (α := ℝ) (finrank ℚ (spaceOn U ∅))]
  refine ⟨Y \ D, sdiff_subset, ?_, ?_⟩
  · have hle : Y \ (Y \ D) ⊆ D := by
      intro x hx
      by_contra hn
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,hn⟩)
    exact (Nat.cast_le.mpr (card_le_card hle)).trans h₀
  intro T
  let P := D ∪ (T ∩ Y)
  have hp : P ⊆ Y := union_subset hsub inter_subset_right
  have hm := hmax P (mem_powerset.mpr hp)
  unfold φ at hm
  have hcard : (P.card:ℝ) ≤ (D.card:ℝ) + T.card := by
    exact_mod_cast (card_union_le D (T ∩ Y)).trans
      (Nat.add_le_add_left (card_le_card inter_subset_left) D.card)
  have hr : (finrank ℚ (spaceOn (U.map (mask (Y \ D))) T):ℝ) + finrank ℚ (spaceOn U D) ≤
      finrank ℚ (spaceOn U P) := by exact_mod_cast trim_rank h D T
  linarith only [hr,hm,mul_le_mul_of_nonneg_left hcard hc.le]

end Cerny.Model
