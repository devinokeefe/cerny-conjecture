module

public import Cerny.RecordsFourMedian

/-! # Localized projections and preimages of small supports -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module Rowan Stat

variable {n t B d : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {G : Draw ι} {X C F S T Z : Finset (Fin n)}
    {W U : Submodule R (Fin n → R)} {τ ρ a : ℝ} {w : List ι}

theorem projRank_local (hw : U ≤ W) (hs : carrier U ⊆ S) (F : Finset (Fin n)) :
    projRank U F + projRank W (F\S) ≤ projRank W F := by
  have he : U ⊓ spaceOn W Fᶜ = spaceOn U Fᶜ := by
    ext b
    constructor
    · exact fun ⟨hb,hu⟩ => mem_spaceOn.mpr ⟨hb,hu.2⟩
    · exact fun h => ⟨h.1,mem_spaceOn.mpr ⟨hw h.1,h.2⟩⟩
  have hu : U ≤ spaceOn W (F\S)ᶜ := by
    intro b hb
    apply mem_spaceOn.mpr
    refine ⟨hw hb,fun x hx => mem_compl.mpr fun hh => ?_⟩
    exact (mem_sdiff.mp hh).2 (hs (supp_carrier hb hx))
  have hl := Submodule.finrank_mono
    (sup_le hu (spaceOn_mono W (compl_le_compl (show F\S ⊆ F from sdiff_subset))))
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U (spaceOn W Fᶜ)
  rw [he] at hd
  have hu₁ := projRank_add U F
  have hw₁ := projRank_add W F
  have hw₂ := projRank_add W (F\S)
  omega

theorem Median.projection (m : Median W X C F τ) (hw : U ≤ W) (hs : carrier U ⊆ S) :
    (projRank U F:ℝ) ≤ 2*τ*S.card := by
  apply le_trans _ (m.local_rank S)
  rw [le_sub_iff_add_le]
  exact_mod_cast projRank_local hw hs F

theorem project_then_map (W : Submodule R (Fin n → R)) (F : Finset (Fin n))
    (f : (Fin n → R) →ₗ[R] (Fin n → R)) :
    finrank R (W.map f) ≤ projRank W F + finrank R ((spaceOn W Fᶜ).map f) := by
  have h₁ := finrank_map_ker W f
  have h₂ := finrank_map_ker (spaceOn W Fᶜ) f
  have h₃ := projRank_add W F
  have h₄ := Submodule.finrank_mono (inf_le_inf_right
    (LinearMap.ker f) (spaceOn_le W Fᶜ))
  omega

theorem spaceOn_map (hw : carrier W ⊆ X) (A : DFA ι (Fin n)) (w : List ι)
    (S : Finset (Fin n)) :
    ∃ T : Finset (Fin n), T.card ≤ 2*(X.card-(A.act X w).card) + S.card ∧
      spaceOn (W.map (push R A w)) S ≤ (spaceOn W T).map (push R A w) := by
  obtain ⟨T,hT,h⟩ := remove_bad_origins X S (fun x => A.evalFrom x w)
  refine ⟨T,hT,?_⟩
  intro v hv
  obtain ⟨⟨b,hb,rfl⟩,hh⟩ := mem_spaceOn.mp hv
  refine ⟨b,mem_spaceOn.mpr ⟨hb,?_⟩,rfl⟩
  intro x hx
  by_contra hn
  have hu := h x (hw (supp_carrier hb hx)) hn
  have he := push_unique (carrier_sub.mp hw b hb) hu.1
  exact hu.2 (hh (mem_supp.mpr (he.symm ▸ mem_supp.mp hx)))

theorem projection_lower (hw : carrier W ⊆ X) (hf : F ⊆ X)
    (A : DFA ι (Fin n)) (w : List ι) :
    ∃ T : Finset (Fin n), T.card ≤ 2*(X.card-(A.act X w).card) ∧
      projRank W (F\T) ≤ finrank R (W.map (push R A w)) := by
  obtain ⟨I,hI,h⟩ := remove_bad_origins X ∅ (fun x => A.evalFrom x w)
  rw [card_empty,add_zero] at hI
  refine ⟨I,hI,le_trans ?_ (projRank_le _ univ)⟩
  apply projRank_map
  intro b hb hz x hx
  have hu := h x (hf (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2
  rw [← push_unique (carrier_sub.mp hw _ hb) hu.1]
  exact hz _ (mem_univ _)

end Cerny.Four

