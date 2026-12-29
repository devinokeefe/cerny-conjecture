module

public import Cerny.ModelFeature

/-!
# Common linear model (59). Exclusive observations

The exclusive contributions of all observations together are bounded
by the domain dimension.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset
open scoped Classical

variable {V W κ : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W]

theorem rank_map_kernel (K : Submodule ℚ V) (f : V →ₗ[ℚ] W) :
    finrank ℚ (K.map f) + finrank ℚ ↥(K ⊓ LinearMap.ker f) = finrank ℚ K := by
  have h := (f.comp K.subtype).finrank_range_add_finrank_ker
  rw [(Submodule.equivMapOfInjective K.subtype K.subtype_injective
    (LinearMap.ker (f.comp K.subtype))).finrank_eq, LinearMap.range_comp,
    LinearMap.ker_comp,Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h

def train (F : κ → V →ₗ[ℚ] W) (P : κ → Prop) : Submodule ℚ V where
  carrier := {x | ∀ i, P i → F i x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {x y} hx hy i hi => by rw [map_add,hx i hi,hy i hi,add_zero]
  smul_mem' := fun c x hx i hi => by rw [map_smul,hx i hi,smul_zero]

def exclusive (F : κ → V →ₗ[ℚ] W) (i : κ) : Submodule ℚ W :=
  (train F (fun j => j ≠ i)).map (F i)

omit [FiniteDimensional ℚ V] in
theorem mem_train {F : κ → V →ₗ[ℚ] W} {P : κ → Prop} {x : V} :
    x ∈ train F P ↔ ∀ i, P i → F i x = 0 := Iff.rfl

theorem exclusive_sum [Fintype κ] (F : κ → V →ₗ[ℚ] W) :
    ∑ i, finrank ℚ (exclusive F i) ≤ finrank ℚ V := by
  have h (I : Finset κ) : (∑ i ∈ I, finrank ℚ (exclusive F i)) +
      finrank ℚ (train F (· ∈ I)) ≤ finrank ℚ V := by
    induction I using Finset.induction_on with
    | empty => rw [sum_empty,zero_add]; exact Submodule.finrank_le _
    | @insert i I hi ih =>
      rw [sum_insert hi]
      let K := train F (· ∈ I)
      have hk : train F (· ∈ insert i I) = K ⊓ LinearMap.ker (F i) := by
        ext x
        simp [K,mem_train,or_imp,forall_and,and_comm]
      have hs : train F (fun j => j ≠ i) ≤ K := by
        intro x hx
        exact mem_train.mpr fun j hj => mem_train.mp hx j (fun he => hi (he ▸ hj))
      have hm : finrank ℚ (exclusive F i) ≤ finrank ℚ (K.map (F i)) :=
        Submodule.finrank_mono (Submodule.map_mono hs)
      rw [hk,add_comm (finrank ℚ (exclusive F i)),add_assoc]
      exact le_trans (add_le_add le_rfl ((add_le_add hm le_rfl).trans_eq
        (rank_map_kernel K (F i)))) ih
  exact le_trans (Nat.le_add_right _ _) (h univ)

omit [FiniteDimensional ℚ V] in
theorem exclusive_perm (F : κ → V →ₗ[ℚ] W) (σ : Equiv.Perm κ) (i : κ) :
    exclusive (F ∘ σ) i = exclusive F (σ i) := by
  have h : train (F ∘ σ) (fun j => j ≠ i) = train F (fun j => j ≠ σ i) := by
    ext x
    rw [mem_train,mem_train]
    constructor
    · intro hx j hj
      obtain ⟨k,rfl⟩ := σ.surjective j
      exact hx k fun h => hj (by rw [h])
    intro hx j hj
    exact hx _ (fun h => hj (σ.injective h))
  rw [exclusive,h]
  rfl

end Cerny.Model
