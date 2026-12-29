module

public import Cerny.ModelDensity
public import Cerny.ModelSampled

/-!
# Common linear model (56). Dimension visible on a random physical sample

For each test individually, discard the missing coordinates and then
trim the projected space. The discarded directions cost at most a quarter
of the original dimension.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset Stat
open scoped Classical

variable {n H d M : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y S : Finset (Fin n)} {a : List ι} {L R : Draw ι}
    {W U : Submodule ℚ (Fin n → ℚ)} {C α ε : ℝ}

abbrev sampling (n M : ℕ) [NeZero n] : FiniteLaw (Fin M → Fin n) :=
  (FiniteLaw.uniformOn univ univ_nonempty).powers M

def rate (C : ℝ) (W : Submodule ℚ (Fin n → ℚ)) (M : ℕ) : ℝ :=
  (n:ℝ)*(1-1/(2*C*finrank ℚ W))^M

theorem Frame.sample [NeZero n] (f : Frame A Y a W L R H d C α ε)
    (g : Fin n → Fin n) (M : ℕ)
    (hg : carrier U ⊆ univ.image g)
    (hd : ∀ T : Finset (Fin n), (finrank ℚ (spaceOn U T):ℝ) ≤ 2*density C W*T.card) :
    (sampling n M).prob (fun v => projRank U (univ.image (g ∘ v)) < finrank ℚ U) ≤
      rate C W M := by
  have he : 2*density C W*n = 2*C*finrank ℚ W := by
    rw [mul_assoc,f.density_mul,mul_assoc]
  have h₁ : 1 ≤ 2*density C W*n := by
    rw [he]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) f.one)
      (by exact_mod_cast f.active)
  simpa only [he,rate] using sampled U _ g M h₁ hg hd

theorem Frame.project [NeZero n] (f : Frame A Y a W L R H d C α ε)
    (hd : 16*C*d ≤ n) (M : ℕ) (j : R.Ω) :
    (sampling n M).prob (fun v =>
      (projRank W (A.act (univ.image v) (R.word j++a)):ℝ) <
        3*(finrank ℚ W:ℝ)/4) ≤ rate C W M := by
  let w := R.word j ++ a
  let T := A.act Y w
  have ht : T ⊆ Y :=
    ((A.act_subset_fullImage Y w).trans (A.fullImage_append_subset _ _)).trans f.image
  have hm : ((Y \ T).card:ℝ) ≤ d := by
    obtain ⟨i⟩ := L.law.exists_sample
    have hr := f.room i j
    rw [card_sdiff_of_subset ht]
    exact Nat.cast_le.mpr (f.loss w (by simp only [w,List.length_append]; omega))
  obtain ⟨S,hs,hs',hu⟩ := trim (carrier_mask W T) f.density_pos
    (f.space_dense.restrict f.base f.density_pos.le hm)
  rw [map_mask_mask,inter_eq_right.mpr hs] at hu
  have hfull : ((Y \ S).card:ℝ) ≤ 3*d := by
    rw [card_sdiff_of_subset (hs.trans ht),Nat.cast_sub (card_le_card (hs.trans ht))]
    rw [card_sdiff_of_subset ht,Nat.cast_sub (card_le_card ht)] at hm
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)] at hs'
    linarith
  have hsmall : 16*density C W*d ≤ finrank ℚ W := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (n:ℝ) from Nat.cast_pos.mpr (Fin.pos A.start))
    calc
      _ = 16*(density C W*n)*d := by ring
      _ = (16*C*d) * finrank ℚ W := by rw [f.density_mul]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
  have hlow : 3*(finrank ℚ W:ℝ)/4 ≤ finrank ℚ (W.map (mask S)) := by
    rw [finrank_mask]
    linarith only [hsmall,f.space_dense.omitRank f.base S,
      mul_le_mul_of_nonneg_left hfull f.density_pos.le]
  let g (x : Fin n) := A.evalFrom x w
  have hg : carrier (W.map (mask S)) ⊆ univ.image g :=
    (carrier_mask ..).trans (hs.trans (A.act_subset_fullImage _ _))
  apply le_trans _ (f.sample g M hg hu)
  apply FiniteLaw.prob_mono
  intro v hv
  rw [projRank_mask,← image_image]
  exact Nat.cast_lt.mp ((Nat.cast_le.mpr
    (projRank_mono W inter_subset_right)).trans_lt (hv.trans_le hlow))

end Cerny.Model
