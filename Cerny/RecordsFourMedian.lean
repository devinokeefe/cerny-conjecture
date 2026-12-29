module

public import Cerny.FourRank

/-!
# Median rank for an invariant row space

Choose the minimum ratio of projection rank to cardinality in excess
of half the chart. This produces a positive price attained on a set
larger than half. We need a second optimum only at double the price.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module Rowan Stat

variable {n t B d : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {G : Draw ι} {X C F S T Z : Finset (Fin n)}
    {W U : Submodule R (Fin n → R)} {τ ρ a : ℝ} {w : List ι}

structure Median (W : Submodule R (Fin n → R)) (X C F : Finset (Fin n)) (τ : ℝ) : Prop where
  positive : 0 < τ
  large : X.card < 2*C.card
  source : C ⊆ X
  target : F ⊆ X
  low : ∀ S ⊆ X, τ*((S.card:ℝ) - X.card/2) ≤ projRank W S
  exact_price : τ*((C.card:ℝ) - X.card/2) = projRank W C
  high : ∀ S ⊆ X, 2*τ*S.card - projRank W S ≤ 2*τ*F.card - projRank W F

theorem median (hw : carrier W ⊆ X) (hs : X.card < 2*(carrier W).card) :
    ∃ τ C F, Median W X C F τ := by
  let L := X.powerset.filter fun S => X.card < 2*S.card
  have hL : L.Nonempty := ⟨_,mem_filter.mpr ⟨mem_powerset.mpr hw,hs⟩⟩
  let P (S : Finset (Fin n)) := (projRank W S:ℝ) / (S.card - X.card/2 : ℝ)
  obtain ⟨C,hC,hmin⟩ := exists_min_image L P hL
  obtain ⟨hc,hc'⟩ := mem_filter.mp hC
  have hcx := mem_powerset.mp hc
  have pos (S : Finset (Fin n)) (h : X.card < 2*S.card) :
      0 < (S.card:ℝ) - X.card/2 := by
    have h' : (X.card:ℝ) < 2*S.card := by exact_mod_cast h
    linarith
  have hp : 0 < P C := by
    refine div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ?_)) (pos C hc')
    intro h
    have hn := card_le_card (union_subset hcx hw)
    rw [card_union_of_disjoint (projRank_zero.mp h)] at hn
    omega
  obtain ⟨F,hF,hmax⟩ := exists_max_image X.powerset
    (fun S => 2*P C*S.card - projRank W S) ⟨_,hc⟩
  refine ⟨P C,C,F,hp,hc',hcx,mem_powerset.mp hF,?_,
    div_mul_cancel₀ _ (pos C hc').ne',fun S hS => hmax S (mem_powerset.mpr hS)⟩
  intro S hS
  by_cases hh : X.card < 2*S.card
  · exact (le_div_iff₀ (pos S hh)).mp
      (hmin S (mem_filter.mpr ⟨mem_powerset.mpr hS,hh⟩))
  have ht : (2:ℝ)*S.card ≤ X.card := by exact_mod_cast le_of_not_gt hh
  exact (mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith only [ht])).trans
    (Nat.cast_nonneg _)

theorem Median.omit (m : Median W X C F τ) (hS : S ⊆ X)
    (hr : projRank W S ≤ projRank W C) :
    S.card + (S\F).card ≤ C.card := by
  have hl := m.low (S ∩ F) (inter_subset_left.trans hS)
  have hh := m.high (S ∪ F) (union_subset hS m.target)
  have hsm : (projRank W (S ∪ F):ℝ) + projRank W (S ∩ F) ≤
      projRank W S + (projRank W F:ℝ) := by exact_mod_cast projRank_submod W S F
  have he : ((S ∪ F).card:ℝ) + (S ∩ F).card = S.card + (F.card:ℝ) := by
    exact_mod_cast card_union_add_card_inter S F
  have hd : ((S\F).card:ℝ) + (S ∩ F).card = S.card := by
    exact_mod_cast card_sdiff_add_card_inter S F
  have ho : (S.card:ℝ) + (S\F).card ≤ C.card := by
    apply le_of_mul_le_mul_left _ m.positive
    linarith only [hl,hh,hsm,m.exact_price,show (projRank W S:ℝ) ≤ projRank W C from Nat.cast_le.mpr hr,
      congrArg (τ * ·) he,congrArg (τ * ·) hd]
  exact_mod_cast ho

theorem Median.local_rank (m : Median W X C F τ) (S : Finset (Fin n)) :
    (projRank W F : ℝ) - projRank W (F\S) ≤ 2*τ*S.card := by
  have h := m.high (F\S) (sdiff_subset.trans m.target)
  have he : (F.card:ℝ) ≤ (F\S).card + (S.card:ℝ) := by
    exact_mod_cast (show F.card ≤ (F\S).card + S.card by
      have : F.card-S.card ≤ (F\S).card := le_card_sdiff _ _
      omega)
  linarith only [h,mul_le_mul_of_nonneg_left he m.positive.le]

end Cerny.Four

