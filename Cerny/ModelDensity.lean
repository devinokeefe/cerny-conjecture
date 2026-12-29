module

public import Cerny.ModelTrim
public import Cerny.RecordsModelFrame

/-!
# Common linear model (56). Support bounds under restriction and enlargement

All estimates are for the original physical coordinates. The parameter c
is the dimension-to-state ratio multiplied by the dispersion constant.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset Stat
open scoped Classical

variable {n H d : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y S : Finset (Fin n)} {a : List ι} {L R : Draw ι}
    {W U : Submodule ℚ (Fin n → ℚ)} {C c α ε e : ℝ}

def Dense (U : Submodule ℚ (Fin n → ℚ)) (c e : ℝ) : Prop :=
  ∀ T : Finset (Fin n), (finrank ℚ (spaceOn U T):ℝ) ≤ c*(T.card+e)

def density (C : ℝ) (W : Submodule ℚ (Fin n → ℚ)) : ℝ :=
  C * finrank ℚ W / n

theorem Frame.density_pos (f : Frame A Y a W L R H d C α ε) : 0 < density C W := by
  exact div_pos (mul_pos (zero_lt_one.trans_le f.one) (Nat.cast_pos.mpr f.active))
    (Nat.cast_pos.mpr (Fin.pos A.start))

theorem Frame.density_mul (_f : Frame A Y a W L R H d C α ε) :
    density C W * n = C * finrank ℚ W :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Fin.pos A.start).ne')

theorem Frame.space_dense (f : Frame A Y a W L R H d C α ε) :
    Dense W (density C W) d := by
  intro T
  rw [density,div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr (Fin.pos A.start)),mul_comm]
  exact f.disperse T

theorem Dense.omitRank (h : Dense W c e) (hb : carrier W ⊆ Y)
    (S : Finset (Fin n)) :
    (finrank ℚ W:ℝ) ≤ projRank W S + c*((Y \ S).card+e) := by
  have he : spaceOn W Sᶜ ≤ spaceOn W (Y \ S) := by
    intro b hv
    obtain ⟨hw,ht⟩ := mem_spaceOn.mp hv
    exact mem_spaceOn.mpr ⟨hw, fun x hx =>
      mem_sdiff.mpr ⟨hb (supp_carrier hw hx),mem_compl.mp (ht hx)⟩⟩
  have hd := (Nat.cast_le.mpr (Submodule.finrank_mono he)).trans (h _)
  exact (show (finrank ℚ W:ℝ) = projRank W S + (finrank ℚ (spaceOn W Sᶜ):ℝ) by
    exact_mod_cast (projRank_add W S).symm).trans_le (add_le_add le_rfl hd)

theorem map_mask_mask (W : Submodule ℚ (Fin n → ℚ)) (S T : Finset (Fin n)) :
    (W.map (mask S)).map (mask T) = W.map (mask (S ∩ T)) := by
  have he (b : Fin n → ℚ) : mask T (mask S b) = mask (S ∩ T) b := by
    funext x
    by_cases hx : x ∈ T <;> simp [hx]
  ext b
  constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b,hb,(he b).symm⟩
  rintro ⟨b,hb,rfl⟩
  exact ⟨_,⟨b,hb,rfl⟩,he b⟩

theorem projRank_mask (W : Submodule ℚ (Fin n → ℚ)) (S T : Finset (Fin n)) :
    projRank (W.map (mask S)) T = projRank W (S ∩ T) := by
  rw [← finrank_mask,map_mask_mask,finrank_mask]

theorem Dense.enlarge (h : Dense W c e) (hb : carrier W ⊆ Y) (hc : 0 ≤ c)
    (hu : W.map (mask S) ≤ U) {a b : ℝ}
    (ha : ((Y \ S).card:ℝ) ≤ a)
    (hU : (finrank ℚ U:ℝ) ≤ finrank ℚ W + c*b) :
    Dense U c (e+a+b) := by
  intro T
  have h₁ := projRank_space_mono hu Tᶜ
  rw [projRank_mask] at h₁
  have h₂ : Y \ (S ∩ Tᶜ) ⊆ Y \ S ∪ T := by
    intro x hx
    obtain ⟨hy,hs⟩ := mem_sdiff.mp hx
    by_cases ht : x ∈ T
    · exact mem_union_right _ ht
    exact mem_union_left _ (mem_sdiff.mpr ⟨hy,fun hm => hs (mem_inter.mpr ⟨hm,mem_compl.mpr ht⟩)⟩)
  have h₃ : ((Y \ (S ∩ Tᶜ)).card:ℝ) ≤ a + T.card := by
    apply (Nat.cast_le.mpr ((card_le_card h₂).trans (card_union_le ..))).trans
    rw [Nat.cast_add]
    exact add_le_add ha le_rfl
  have h₄ : (projRank U Tᶜ:ℝ) + finrank ℚ (spaceOn U T) = finrank ℚ U := by
    have h' := projRank_add U Tᶜ
    rw [compl_compl] at h'
    exact_mod_cast h'
  linarith only [h.omitRank hb (S ∩ Tᶜ),mul_le_mul_of_nonneg_left h₃ hc,h₄,hU,
    (Nat.cast_le (α:=ℝ)).mpr h₁]

theorem Dense.restrict (h : Dense W c e) (hb : carrier W ⊆ Y) (hc : 0 ≤ c)
    {a : ℝ} (ha : ((Y \ S).card:ℝ) ≤ a) :
    Dense (W.map (mask S)) c (e+a) := by
  have hu : (finrank ℚ (W.map (mask S)):ℝ) ≤ finrank ℚ W + c*0 := by
    rw [mul_zero,add_zero,finrank_mask]
    exact Nat.cast_le.mpr (projRank_le ..)
  simpa only [add_zero] using h.enlarge hb hc le_rfl ha hu

end Cerny.Model
