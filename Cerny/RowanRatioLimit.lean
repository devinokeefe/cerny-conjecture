module

public import Cerny.RowanRatio

/-!
# Rowan. Convergence estimates on the pre-two chart
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan.First

open Filter Real
open scoped Topology

universe u

variable {S : Sequence.{u}} {x y p ξ Q : ℝ}

theorem rank_ratio {a w : (i : ℕ) → List (S.Letter i)}
    (hd : Tendsto (fun i => S.wordDensity i (a i)) atTop (𝓝 x))
    (hy : 0 < y)
    (hw : Tendsto (fun i => S.wordDensity i (w i)) atTop (𝓝 y)) :
    Tendsto (fun i => ((S.A i).rank (a i) : ℝ) / (S.A i).rank (w i)) atTop (𝓝 (x/y)) := by
  apply (hd.div hw hy.ne').congr'
  filter_upwards with i
  unfold Sequence.wordDensity
  exact div_div_div_cancel_right₀ (S.real_size_pos i).ne' _ _

theorem ratio_close {a w : (i : ℕ) → List (S.Letter i)} {k : ℕ}
    (hd : Tendsto (fun i => S.wordDensity i (a i)) atTop (𝓝 x))
    (hy : 0 < y) (hk : x = k*y)
    (hw : Tendsto (fun i => S.wordDensity i (w i)) atTop (𝓝 y)) :
    ∀ᶠ i in atTop, |((S.A i).rank (a i) : ℝ) / (S.A i).rank (w i) - k| ≤ 1/10 := by
  have ht := rank_ratio hd hy hw
  rw [hk, mul_div_cancel_right₀ _ hy.ne'] at ht
  have hl := (ht.sub_const k).abs
  simp only [sub_self, abs_zero] at hl
  exact (hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10))).mono fun _ hi => hi.le

theorem cost_zero {B : ℕ → ℕ} (hQ : p < Q)
    (hb : ∀ᶠ i in atTop, (B i : ℝ) ≤ (S.n i:ℝ)^p) :
    Tendsto (fun i => (B i:ℝ) / (S.n i:ℝ)^Q) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => 1 / (S.n i:ℝ)^(Q-p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (sub_pos.mpr hQ)).comp S.size_tendsto)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [hb] with i hi
  apply (div_le_div_of_nonneg_right hi (rpow_nonneg (Nat.cast_nonneg _) Q)).trans_eq
  rw [rpow_sub (S.real_size_pos i), one_div, inv_div]

theorem cost_identity {n : ℝ} (hn : 0 < n) (Q a : ℝ) :
    n^(1-Q) * a = a / n^Q * n := by
  rw [rpow_sub hn, rpow_one]
  ring

theorem real_gap {t : ℝ} (ht : 0 < t) :
    (∃ j : ℕ, 1 ≤ j ∧ (j:ℝ) = t) ∨
      ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℕ, δ ≤ |(j:ℝ)-t| := by
  let j := ⌊t⌋₊
  have hj : (j : ℝ) ≤ t := Nat.floor_le ht.le
  rcases hj.eq_or_lt with he|hl
  · exact Or.inl ⟨j, Nat.cast_pos.mp (he.symm ▸ ht : (0:ℝ) < j), he⟩
  right
  refine ⟨min (t-j) ((j:ℝ)+1-t),
    lt_min (sub_pos.mpr hl) (sub_pos.mpr (Nat.lt_floor_add_one _)), ?_⟩
  intro i
  by_cases hi : i ≤ j
  · apply (min_le_left _ _).trans
    apply le_trans _ (neg_le_abs _)
    linarith only [show (i:ℝ) ≤ j from Nat.cast_le.mpr hi]
  · apply (min_le_right _ _).trans
    apply le_trans _ (le_abs_self _)
    have hu : (j:ℝ)+1 ≤ i := by exact_mod_cast (by omega : j+1 ≤ i)
    linarith only [hu]

end Cerny.Rowan.First
