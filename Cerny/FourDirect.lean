module

public import Cerny.FourRank

/-!
# Simultaneous counts (40). Additivity on disjoint projected supports

We compare the subspaces vanishing on the chosen coordinates.
This avoids any choice of compatible bases across classes.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module
open scoped Classical

variable {n : ℕ} {κ R : Type*} [Field R] {S : Finset (Fin n)}
    {V W : Submodule R (Fin n → R)}

theorem projRank_sup (h : ∀ x ∈ S, x ∈ carrier V → x ∉ carrier W) :
    projRank (V ⊔ W) S = projRank V S + projRank W S := by
  have hk {b : Fin n → R} : supp b ⊆ Sᶜ ↔ ∀ x ∈ S, b x = 0 := by
    simp [supp_sub]
  have hi : spaceOn V Sᶜ ⊓ spaceOn W Sᶜ = V ⊓ W := by
    apply le_antisymm (inf_le_inf (spaceOn_le _ _) (spaceOn_le _ _))
    rintro b ⟨hv,hw⟩
    have hz : supp b ⊆ Sᶜ := by
      apply hk.mpr
      intro x hx
      by_contra hn
      exact h x hx (mem_carrier.mpr ⟨b,hv,hn⟩) (mem_carrier.mpr ⟨b,hw,hn⟩)
    exact ⟨⟨hv,hz⟩,hw,hz⟩
  have hu : spaceOn V Sᶜ ⊔ spaceOn W Sᶜ = spaceOn (V ⊔ W) Sᶜ := by
    apply le_antisymm (sup_le (fun _ hb => mem_spaceOn.mpr ⟨(show V ≤ V ⊔ W from le_sup_left) hb.1,hb.2⟩)
      (fun _ hb => mem_spaceOn.mpr ⟨(show W ≤ V ⊔ W from le_sup_right) hb.1,hb.2⟩))
    rintro b ⟨hb,hb'⟩
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hb
    have he (x) (hx : x ∈ S) : v x = 0 ∧ w x = 0 := by
      have hz : v x + w x = 0 := hk.mp hb' x hx
      by_cases hv' : v x = 0
      · exact ⟨hv',by simpa [hv'] using hz⟩
      have hw' : w x ≠ 0 := fun he => hv' (by simpa [he] using hz)
      exact False.elim (h x hx (mem_carrier.mpr ⟨v,hv,hv'⟩) (mem_carrier.mpr ⟨w,hw,hw'⟩))
    exact Submodule.mem_sup.mpr ⟨v,⟨hv,hk.mpr fun x hx => (he x hx).1⟩,
      w,⟨hw,hk.mpr fun x hx => (he x hx).2⟩,rfl⟩
  have hl := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hf := Submodule.finrank_sup_add_finrank_inf_eq (spaceOn V Sᶜ) (spaceOn W Sᶜ)
  rw [hu,hi] at hf
  have ha := projRank_add (V ⊔ W) S
  have hb := projRank_add V S
  have hc := projRank_add W S
  omega

def joined (F : κ → Set (Fin n → R)) (I : Finset κ) : Submodule R (Fin n → R) :=
  Submodule.span R {b | ∃ i ∈ I, b ∈ F i}

theorem joined_insert (F : κ → Set (Fin n → R)) (I : Finset κ) (i : κ) :
    joined F (insert i I) = Submodule.span R (F i) ⊔ joined F I := by
  unfold joined
  rw [← Submodule.span_union]
  congr 1
  ext b
  simp

theorem projRank_joined (F : κ → Set (Fin n → R))
    (h : ∀ x ∈ S, ∀ i j, x ∈ carrier (Submodule.span R (F i)) →
      x ∈ carrier (Submodule.span R (F j)) → i = j) (I : Finset κ) :
    projRank (joined F I) S = ∑ i ∈ I, projRank (Submodule.span R (F i)) S := by
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty,projRank_zero,disjoint_left]
    intro x _ hx
    obtain ⟨b,⟨i,hi,_⟩,_⟩ := carrier_span.mp hx
    exact notMem_empty _ hi
  | @insert i I hi ih =>
    rw [joined_insert,sum_insert hi,← ih]
    apply projRank_sup
    intro x hx h₁ h₂
    obtain ⟨b,⟨j,hj,hb⟩,hz⟩ := carrier_span.mp h₂
    have he := h x hx i j h₁ (carrier_span.mpr ⟨b,hb,hz⟩)
    exact hi (he.symm ▸ hj)

end Cerny.Four
