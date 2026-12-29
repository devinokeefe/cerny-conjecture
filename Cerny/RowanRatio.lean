module

public import Cerny.RowanFirst

/-!
# Rowan. Integer ratios at the pre-two chart

Returning through a mixer preserves the chart counting row up to twice
its loss. The all-word rank price then calibrates the counts of the
last word itself. This comparison also applies to a first post-two
price.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Stat Chart Finset

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {G : Draw ι} {ρ b p : ℝ} {w : List ι}

theorem Route.ratio_error (g : Route A Y G B d ρ)
    (hb : b = Y.card / (A.rank w : ℝ)) (hp : 0 ≤ p) (hw : A.PriceMinimizer p w) :
    ∑ x ∈ A.fullImage w, |counts A Y w x - b| ≤
      2*d + 2*(b * p * (w.length + (B:ℝ)) + Y.card * ρ) := by
  have hm : b * (A.rank w : ℝ) = Y.card := by
    rw [hb, div_mul_cancel₀ _ (Nat.cast_pos.mpr (A.rank_pos w) : 0 < (A.rank w:ℝ)).ne']
  have hb' : 0 ≤ b := by rw [hb]; positivity
  have he := excess_scaled g.nonempty (A.fullImage_nonempty w) g.mix g.room
    zero_le_one hb' ((one_mul _).trans hm.symm) hp hw.loss_image
  rw [one_smul, one_mul] at he
  let f := A.pushRow w (row A Y G)
  have hc : (∑ x ∈ A.fullImage w, |f x - counts A Y w x|) ≤ 2*d := by
    have h := Scale.push_lone A w (row A Y G) (setRow Y)
    apply le_trans _ (h.trans g.close)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
  have hd : (∑ x ∈ A.fullImage w, |f x - b|) ≤
      2*(b * p * (w.length + (B:ℝ)) + Y.card * ρ) := by
    have hs (x : Fin n) : |f x - b| ≤ b - f x + 2 * max (f x - b) 0 := by
      apply abs_le.mpr
      constructor <;> linarith only [le_max_left (f x - b) 0, le_max_right (f x - b) 0]
    have hf : ∑ x ∈ A.fullImage w, f x = Y.card := by
      unfold f
      rw [sum_push_image, row_mass]
    have hm' : ((A.fullImage w).card:ℝ)*b = Y.card := (mul_comm _ _).trans hm
    apply (sum_le_sum (fun x _ => hs x)).trans
    rw [sum_add_distrib, sum_sub_distrib, hf, sum_const, nsmul_eq_mul, hm',
      sub_self, zero_add, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (he w)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _)
  apply le_trans _ (add_le_add hc hd)
  rw [← sum_add_distrib]
  exact sum_le_sum fun x _ => by
    rw [abs_sub_comm (f x) (counts A Y w x)]
    exact abs_sub_le _ _ _

theorem Route.ratio_gap (g : Route A Y G B d ρ)
    (hb : b = Y.card / (A.rank w : ℝ)) (hp : 0 ≤ p) (hw : A.PriceMinimizer p w)
    {j δ : ℝ} (hgap : ∀ k : ℕ, δ ≤ |(k:ℝ) - j|) :
    δ * (A.rank w : ℝ) ≤
      2*d + 2*(b * p * (w.length + (B:ℝ)) + Y.card * ρ) + n * |b-j| := by
  have hl (x : Fin n) : δ ≤ |counts A Y w x - b| + |b-j| := by
    have he : counts A Y w x = ((A.hits Y w {x}).card : ℝ) := by
      rw [counts_apply, ← A.sum_flag_hits]
      simp only [mem_singleton]
    exact (show δ ≤ |counts A Y w x - j| from he.symm ▸ hgap _).trans (abs_sub_le _ _ _)
  have h := sum_le_sum (s := A.fullImage w) (fun x _ => hl x)
  rw [sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ δ] at h
  have hn := (A.rank_le_card w).trans_eq (Fintype.card_fin n)
  exact h.trans (add_le_add (g.ratio_error hb hp hw)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (abs_nonneg _)))

end Cerny.Rowan
