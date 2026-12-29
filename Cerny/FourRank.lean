module

public import Cerny.FourSupport

/-!
# Median rank (21). Rank of the readings on specified coordinates

Projection rank is the codimension of the subspace vanishing on
the tested coordinates. The same definition applies over every field.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module
open scoped Classical

variable {n : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {X S T : Finset (Fin n)} {g : List ι}
    {b : Fin n → R} {V W : Submodule R (Fin n → R)}

def spaceOn (W : Submodule R (Fin n → R)) (S : Finset (Fin n)) :
    Submodule R (Fin n → R) where
  carrier := {b | b ∈ W ∧ supp b ⊆ S}
  zero_mem' := ⟨W.zero_mem,supp_sub.mpr fun _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨hu,hs⟩ ⟨hv,ht⟩
    exact ⟨W.add_mem hu hv,supp_sub.mpr fun i hi => by
      rw [Pi.add_apply,supp_sub.mp hs i hi,supp_sub.mp ht i hi,add_zero]⟩
  smul_mem' := by
    rintro a b ⟨hb,hs⟩
    exact ⟨W.smul_mem a hb,supp_sub.mpr fun i hi => by
      rw [Pi.smul_apply,supp_sub.mp hs i hi,smul_zero]⟩

theorem mem_spaceOn : b ∈ spaceOn W S ↔ b ∈ W ∧ supp b ⊆ S := Iff.rfl

theorem spaceOn_le (W : Submodule R (Fin n → R)) (S : Finset (Fin n)) :
    spaceOn W S ≤ W :=
  fun _ hb => (mem_spaceOn.mp hb).1

theorem spaceOn_mono (W : Submodule R (Fin n → R)) (hs : S ⊆ T) :
    spaceOn W S ≤ spaceOn W T :=
  fun _ hb => mem_spaceOn.mpr ⟨hb.1,hb.2.trans hs⟩

theorem spaceOn_eq :
    spaceOn W S = W ↔ carrier W ⊆ S := by
  rw [carrier_sub]
  constructor
  · intro h b hb
    exact (mem_spaceOn.mp (h.symm ▸ hb : b ∈ spaceOn W S)).2
  · exact fun h => le_antisymm (spaceOn_le ..) fun b hb => mem_spaceOn.mpr ⟨hb,h b hb⟩

theorem spaceOn_inter (W : Submodule R (Fin n → R)) (S T : Finset (Fin n)) :
    spaceOn W (S ∩ T) = spaceOn W S ⊓ spaceOn W T := by
  refine le_antisymm (le_inf (spaceOn_mono W inter_subset_left)
    (spaceOn_mono W inter_subset_right)) ?_
  rintro b ⟨⟨hb,hs⟩,_,ht⟩
  exact mem_spaceOn.mpr ⟨hb,subset_inter hs ht⟩

def projRank (W : Submodule R (Fin n → R)) (S : Finset (Fin n)) : ℕ :=
  finrank R W - finrank R (spaceOn W Sᶜ)

theorem projRank_add (W : Submodule R (Fin n → R)) (S : Finset (Fin n)) :
    projRank W S + finrank R (spaceOn W Sᶜ) = finrank R W :=
  Nat.sub_add_cancel (Submodule.finrank_mono (spaceOn_le _ _))

theorem projRank_le (W : Submodule R (Fin n → R)) (S : Finset (Fin n)) :
    projRank W S ≤ finrank R W := Nat.sub_le _ _

theorem projRank_mono (W : Submodule R (Fin n → R)) (h : S ⊆ T) :
    projRank W S ≤ projRank W T :=
  Nat.sub_le_sub_left (Submodule.finrank_mono (spaceOn_mono W (compl_le_compl h))) _

theorem projRank_zero : projRank W S = 0 ↔ Disjoint S (carrier W) := by
  have h : projRank W S = 0 ↔ spaceOn W Sᶜ = W := by
    unfold projRank
    rw [Nat.sub_eq_zero_iff_le]
    exact ⟨Submodule.eq_of_le_of_finrank_le (spaceOn_le _ _),
      fun he => by rw [he]⟩
  rw [h,spaceOn_eq,disjoint_left]
  constructor
  · exact fun hs _ hx hv => (mem_compl.mp (hs hv)) hx
  · exact fun hs _ hv => mem_compl.mpr fun hx => hs hx hv

theorem projRank_carrier (h : carrier W ⊆ X) : projRank W X = finrank R W := by
  have hz : spaceOn W Xᶜ = ⊥ := by
    apply bot_unique
    rintro b ⟨hb,hx⟩
    change b = 0
    funext x
    by_contra hn
    exact (mem_compl.mp (hx (mem_supp.mpr hn))) (h (mem_carrier.mpr ⟨b,hb,hn⟩))
  rw [projRank,hz,finrank_bot,Nat.sub_zero]

theorem finrank_spaceOn (h : carrier W ⊆ X) (S : Finset (Fin n)) :
    finrank R (spaceOn W S) = finrank R W - projRank W (X \ S) := by
  have he : spaceOn W (X \ S)ᶜ = spaceOn W S := by
    ext b
    rw [mem_spaceOn,mem_spaceOn]
    apply and_congr_right
    intro hb
    have hb' := carrier_sub.mp h _ hb
    constructor
    · exact fun hp x hx => Classical.byContradiction fun hu =>
        (mem_compl.mp (hp hx)) (mem_sdiff.mpr ⟨hb' hx,hu⟩)
    · exact fun hp _ hx => mem_compl.mpr fun hu => (mem_sdiff.mp hu).2 (hp hx)
  have hl := projRank_add W (X \ S)
  rw [he] at hl
  omega

theorem projRank_submod (W : Submodule R (Fin n → R)) (S T : Finset (Fin n)) :
    projRank W (S ∪ T) + projRank W (S ∩ T) ≤ projRank W S + projRank W T := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (spaceOn W Sᶜ) (spaceOn W Tᶜ)
  have hl := Submodule.finrank_mono (sup_le
    (spaceOn_mono W (show Sᶜ ⊆ Sᶜ ∪ Tᶜ from subset_union_left))
    (spaceOn_mono W (show Tᶜ ⊆ Sᶜ ∪ Tᶜ from subset_union_right)))
  have hu := projRank_add W (S ∪ T)
  have hi := projRank_add W (S ∩ T)
  rw [compl_union,spaceOn_inter] at hu
  rw [compl_inter] at hi
  have hs := projRank_add W S
  have ht := projRank_add W T
  omega

theorem finrank_map_ker (W : Submodule R (Fin n → R))
    (f : (Fin n → R) →ₗ[R] (Fin n → R)) :
    finrank R (W.map f) + finrank R ↥(W ⊓ LinearMap.ker f) = finrank R W := by
  have h := (f.comp W.subtype).finrank_range_add_finrank_ker
  rw [(Submodule.equivMapOfInjective W.subtype W.subtype_injective
    (LinearMap.ker (f.comp W.subtype))).finrank_eq, LinearMap.range_comp,
    LinearMap.ker_comp,Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h

theorem projRank_space_mono (h : V ≤ W) (S : Finset (Fin n)) :
    projRank V S ≤ projRank W S := by
  have he : V ⊓ spaceOn W Sᶜ = spaceOn V Sᶜ := by
    ext b
    constructor
    · exact fun ⟨hb,hb'⟩ => mem_spaceOn.mpr ⟨hb,(mem_spaceOn.mp hb').2⟩
    · exact fun hb => ⟨hb.1,mem_spaceOn.mpr ⟨h hb.1,hb.2⟩⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq V (spaceOn W Sᶜ)
  rw [he] at hdim
  have hle := Submodule.finrank_mono (sup_le h (spaceOn_le W Sᶜ))
  have h₁ := projRank_add V S
  have h₂ := projRank_add W S
  omega

theorem projRank_map (f : (Fin n → R) →ₗ[R] (Fin n → R))
    (h : ∀ b ∈ W, (∀ x ∈ T, f b x = 0) → ∀ x ∈ S, b x = 0) :
    projRank W S ≤ projRank (W.map f) T := by
  let U := spaceOn (W.map f) Tᶜ
  let L := W ⊓ U.comap f
  have hL : L ≤ spaceOn W Sᶜ := by
    rintro b ⟨hb,hb'⟩
    have hb'' := (mem_spaceOn.mp (show f b ∈ U from hb')).2
    refine mem_spaceOn.mpr ⟨hb,supp_sub.mpr fun x hx => ?_⟩
    exact h b hb (fun z hz => supp_sub.mp hb'' z (by simpa using hz)) x (by simpa using hx)
  have hu : U ≤ L.map f := by
    rintro b hb
    obtain ⟨c,hc,rfl⟩ := (mem_spaceOn.mp hb).1
    exact ⟨c,⟨hc,hb⟩,rfl⟩
  have hk : W ⊓ LinearMap.ker f ≤ L ⊓ LinearMap.ker f := by
    rintro b ⟨hb,hb'⟩
    refine ⟨⟨hb,?_⟩,hb'⟩
    change f b ∈ U
    rw [LinearMap.mem_ker.mp hb']
    exact U.zero_mem
  have hm : finrank R L ≤ finrank R (spaceOn W Sᶜ) := Submodule.finrank_mono hL
  have hs := projRank_add W S
  have ht : projRank (W.map f) T + finrank R U = finrank R (W.map f) := projRank_add _ _
  have h₁ := finrank_map_ker W f
  have h₂ := finrank_map_ker L f
  have h₃ := Submodule.finrank_mono hu
  have h₄ := Submodule.finrank_mono hk
  omega

theorem projRank_pull (h : carrier W ⊆ X) (hg : ∀ b ∈ W, push R A g b ∈ W)
    (hs : ∀ x ∈ S, UniqueOrigin X (fun y => A.evalFrom y g) x)
    (ht : A.act S g ⊆ T) : projRank W S ≤ projRank W T := by
  have hm : W.map (push R A g) ≤ W := Submodule.map_le_iff_le_comap.mpr fun b hb => hg b hb
  apply le_trans _ (projRank_space_mono hm T)
  apply projRank_map
  intro b hb hz x hx
  rw [← push_unique (carrier_sub.mp h b hb) (hs x hx)]
  exact hz _ (ht (A.mem_act.mpr ⟨x,hx,rfl⟩))

end Cerny.Four
