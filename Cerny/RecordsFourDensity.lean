module

public import Cerny.RecordsFourShrink

/-! # Fixed suffix. Lower and upper bounds in terms of the median price -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module Rowan Stat

variable {n t B d : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {G : Draw ι} {X C F S T Z : Finset (Fin n)}
    {W U : Submodule R (Fin n → R)} {τ ρ a : ℝ} {w : List ι}

theorem Median.lower (m : Median W X C F τ) (hw : carrier W ⊆ X)
    (h : Short A X B d w)
    (ht : 4*((X\F).card + 2*(d:ℝ)) ≤ X.card) :
    τ*X.card ≤ 4*(finrank R (W.map (push R A w)):ℝ) := by
  obtain ⟨I,hi,hI⟩ := projection_lower hw m.target A w
  have hc : (I.card:ℝ) ≤ 2*d := by exact_mod_cast hi.trans (Nat.mul_le_mul_left 2 h.2.2)
  have hv : (X.card:ℝ) ≤ (X\F).card + (F\I).card + (I.card:ℝ) := by
    exact_mod_cast (show X.card ≤ (X\F).card + (F\I).card + I.card by
      have h₁ : X.card - F.card ≤ (X\F).card := le_card_sdiff _ _
      have h₂ : F.card - I.card ≤ (F\I).card := le_card_sdiff _ _
      omega)
  have hl : (X.card:ℝ) ≤ 4*((F\I).card - X.card/2 : ℝ) := by
    linarith only [hc,hv,ht]
  have hh := (m.low (F\I) (sdiff_subset.trans m.target)).trans (Nat.cast_le.mpr hI)
  linarith only [hh, mul_le_mul_of_nonneg_left hl m.positive.le]

theorem Median.upper (m : Median W X C F τ) (hw : carrier W ⊆ X)
    (h : Short A X (t*B) (t*d) w)
    (htrim : ∀ U ≤ W, carrier U ⊆ X\F →
      (finrank R (U.map (push R A w)):ℝ) ≤ t*(2*τ*(X\F).card))
    (S : Finset (Fin n)) :
    (finrank R (spaceOn (W.map (push R A w)) S):ℝ) ≤
      2*τ*(2*(t:ℝ)*d + S.card + t*((X\F).card:ℝ)) := by
  obtain ⟨T,ht,hT⟩ := spaceOn_map hw A w S
  let V := spaceOn W T
  have hV : V ≤ W := spaceOn_le _ _
  have hp : (projRank V F:ℝ) ≤ 2*τ*T.card :=
    m.projection hV (carrier_sub.mpr fun _ hb => (mem_spaceOn.mp hb).2)
  have hc : carrier (spaceOn V Fᶜ) ⊆ X\F := by
    intro x hx
    obtain ⟨b,hb,hx⟩ := mem_carrier.mp hx
    exact mem_sdiff.mpr ⟨hw (mem_carrier.mpr ⟨b,hV hb.1,hx⟩),
      mem_compl.mp (hb.2 (mem_supp.mpr hx))⟩
  have hh := htrim _ ((spaceOn_le V Fᶜ).trans hV) hc
  have hl : (T.card:ℝ) ≤ 2*(t:ℝ)*d + S.card := by
    have h₁ := ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h.2.2) S.card)
    rw [← Nat.mul_assoc] at h₁
    exact_mod_cast h₁
  apply (Nat.cast_le.mpr ((Submodule.finrank_mono hT).trans
    (project_then_map V F (push R A w)))).trans
  rw [Nat.cast_add]
  linarith only [hp,hh,mul_le_mul_of_nonneg_left hl m.positive.le]

end Cerny.Four

