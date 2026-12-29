module

public import Cerny.PulseSequenceVolume

/-!
# Marker amplification (8), (10). Local decrease outside a small exceptional set

All original cells here are computed on Y. The potential is measured
only on the surviving set Z. A cell with few omissions in Z ∩ H
retains enough classmates to force a large expected decrease unless
a large cluster is already available.
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse.Sequential

open Finset Real

variable {σ κ : Type*} [DecidableEq σ] [DecidableEq κ]
    {Y Z H : Finset σ} {x : σ} {f : σ → κ} {d : σ → σ → ℝ} {r : ℝ} {K : ℕ}

def near (Z H : Finset σ) (d : σ → σ → ℝ) (r : ℝ) (x : σ) :=
  (Z ∩ H).filter fun y => d x y ≤ r

theorem local_wide (hz : Z ⊆ Y) (hr : 0 ≤ r) (hd : ∀ x y, 0 ≤ d x y)
    (hx : x ∈ Z) (hk : K < (part Y f (f x)).card)
    (hy : 4*(part Y f (f x) \ (Z ∩ H)).card ≤ (part Y f (f x)).card)
    (hs : 8*(near Z H d r x).card < K) :
    r/2 ≤ localCost Z f d x := by
  let C := part Y f (f x)
  let T := part Z f (f x)
  let F := (C ∩ (Z ∩ H)) \ near Z H d r x
  have htc : T ⊆ C := filter_subset_filter _ hz
  have hft : F ⊆ T := by
    intro y h
    obtain ⟨hc,hz'⟩ := mem_inter.mp (mem_sdiff.mp h).1
    exact mem_filter.mpr ⟨(mem_inter.mp hz').1,(mem_filter.mp hc).2⟩
  have hcard : (T.card:ℝ) ≤ 2 * (F.card:ℝ) := by
    have h₁ := card_sdiff_add_card_inter C (Z ∩ H)
    have h₂ := card_sdiff_add_card_inter (C ∩ (Z ∩ H)) (near Z H d r x)
    have h₃ : ((C ∩ (Z ∩ H)) ∩ near Z H d r x).card ≤ (near Z H d r x).card :=
      card_le_card inter_subset_right
    change 4 * (C \ (Z ∩ H)).card ≤ C.card at hy
    change K < C.card at hk
    change F.card + _ = _ at h₂
    have := card_le_card htc
    exact_mod_cast (show T.card ≤ 2 * F.card by omega)
  have hdp : (F.card:ℝ) * r ≤ ∑ y ∈ T, d x y := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hft (fun y _ _ => hd x y))
    apply sum_le_sum
    intro y hm
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hm
    exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨(mem_inter.mp hy).2,h.le⟩)
  apply (le_div_iff₀ (Nat.cast_pos.mpr (part_positive hx f))).mpr
  change r / 2 * (T.card:ℝ) ≤ _
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hcard hr]) hdp

def regular (Y Z H : Finset σ) (f : σ → κ) (K : ℕ) :=
  Z \ (small Y f (K+1) ∪ saturated Y f (Z ∩ H))

theorem regular_card (hz : Z ⊆ Y)
    (hs : 16*((small Y f (K+1)).card + (Y \ Z).card + (Y \ H).card) ≤ Y.card) :
    Y.card ≤ 2*(regular Y Z H f K).card := by
  have h₁ := saturated_card f Y (Z ∩ H)
  have h₂ : (Y \ (Z ∩ H)).card ≤ (Y \ Z).card + (Y \ H).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro i hi
    simp only [mem_union, mem_sdiff, mem_inter] at hi ⊢
    tauto
  let M := small Y f (K+1) ∪ saturated Y f (Z ∩ H)
  have hm : M.card ≤ (small Y f (K+1)).card + (saturated Y f (Z ∩ H)).card :=
    card_union_le _ _
  have he := card_sdiff_add_card_inter Z M
  have hi : (Z ∩ M).card ≤ M.card := card_le_card inter_subset_right
  have hj := card_sdiff_of_subset hz
  have hk := card_le_card hz
  change Y.card ≤ 2*(Z \ M).card
  omega

theorem spread (hz : Z ⊆ Y) (hr : 0 ≤ r) (hd : ∀ x y, 0 ≤ d x y)
    (hs : 16*((small Y f (K+1)).card + (Y \ Z).card + (Y \ H).card) ≤ Y.card)
    (hnear : ∀ x, 8*(near Z H d r x).card < K) :
    (Y.card:ℝ) * r / 4 ≤ ∑ x ∈ Z, localCost Z f d x := by
  let U := regular Y Z H f K
  have hu : U ⊆ Z := sdiff_subset
  have ht : (Y.card:ℝ) ≤ 2*U.card := by exact_mod_cast regular_card hz hs
  apply le_trans (b := ∑ _x ∈ U, r / 2)
  · rw [sum_const,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right ht hr]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu ?_)
  · apply sum_le_sum
    intro x h
    obtain ⟨hx,hn⟩ := mem_sdiff.mp h
    refine local_wide hz hr hd hx ?_ ?_ (hnear x)
    · exact lt_of_not_ge fun hk => hn
        (mem_union_left _ (mem_filter.mpr ⟨hz hx, Nat.lt_succ_iff.mpr hk⟩))
    exact le_of_not_gt fun hh => hn
      (mem_union_right _ (mem_filter.mpr ⟨hz hx,hh⟩))
  intro x _ _
  exact div_nonneg (sum_nonneg fun _ _ => hd _ _) (Nat.cast_nonneg _)

end Cerny.Pulse.Sequential
