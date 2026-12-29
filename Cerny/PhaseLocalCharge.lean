module

public import Cerny.PhasePricedGrowth
public import Cerny.SelectorLocal

/-!
# B.4. Local comparison horizon

The exponential charge rises by a factor exp(r) over one short
horizon. The price shift bound has room for this factor in the log.
-/

@[expose] public section

namespace Cerny.Phase.Scales.Sizes

open Lists

variable {n : ℕ} {r R P : ℝ} (h : Sizes n r R)

include h

lemma horizon_pos : 0 < (horizon n R : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.horizon_many)

lemma local_rate (hp : P ≤ r) :
    P / (n : ℝ) ^ 2 * n ≤ slopeCost n r R / 3 := by
  have hn := h.npos
  have hl : 3 * P ≤ r ^ 2 := by nlinarith [h.minor]
  have hm : 3 * P ≤ r ^ 2 * R ^ 32 := hl.trans
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h.R1))
  rw [slopeCost, show P / (n : ℝ) ^ 2 * n = P / n by field_simp,
    div_le_div_iff₀ hn (by norm_num), div_mul_cancel₀ _ hn.ne']
  linarith

lemma local_shift :
    2 * (r * (n / (horizon n R : ℝ))) ≤ slopeCost n r R / 3 := by
  have hn := h.npos
  have hh := h.horizon_pos
  have hr := h.rpos
  have hR := h.Rpos
  have hs : shift n R ≤ (horizon n R : ℝ) := by
    linarith [shift_small (n := n) (R := R), (Nat.cast_le (α := ℝ)).mpr
      (path_short (n := n) (R := R))]
  have h₀ := h.shift_pos
  have hsmall : 2400 * r ≤ r ^ 2 := by nlinarith [h.minor]
  rw [slopeCost, ← mul_div_assoc, ← mul_div_assoc, div_div,
    div_le_div_iff₀ hh (by positivity)]
  calc
    _ = 6 * r * (n : ℝ) ^ 2 := by ring
    _ ≤ 6 * r * (400 * shift n R * R ^ 32) := mul_le_mul_of_nonneg_left h.area (by positivity)
    _ = 2400 * r * R ^ 32 * shift n R := by ring
    _ ≤ _ := by gcongr

/-- B.4.60. The local barrier satisfies the same incremental price contract. -/
theorem local_charges {K : ℝ} (hp : 0 ≤ P) (hp' : P ≤ r) :
    Charges n (localPrice (P / (n : ℝ) ^ 2) r K (horizon n R)) (slopeCost n r R) :=
  charges_local (div_nonneg hp (sq_nonneg _)) h.rpos.le h.horizon_pos h.cost_nonneg
    (by linarith [h.cost_small]) (h.local_rate hp') h.local_shift

variable {α : Type*} {A : DFA α (Fin n)} {w : List α}

/-- B.4.61. The two input comparisons follow from bounded append loss.
Using the full rank in place of the rank after w only improves the first one. -/
theorem local_bounds (hp : 0 ≤ P) (hp' : P ≤ r)
    (hloss : LossThrough A w (P / (n : ℝ) ^ 2) (w.length + 3 * horizon n R)) :
    RankBounds A w (path n R) (localPrice (P / (n : ℝ) ^ 2) r w.length (horizon n R)) := by
  have hp₀ := div_nonneg hp (sq_nonneg (n : ℝ))
  have hc : Real.log (Fintype.card (Fin n) + 1 : ℝ) ≤ r := by
    simpa only [Fintype.card_fin] using h.log
  have hj : path n R ≤ horizon n R := path_short
  have hL := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hp₀).trans
    (h.price_small hp hp').le
  apply local_rank_bounds hp₀ hL hc h.horizon_pos
  · intro v hv
    have hv' : v.length ≤ w.length + horizon n R := by exact_mod_cast hv
    have hsub : (A.act (A.fullImage w) v).card ≤ A.rank v :=
      Finset.card_le_card (A.act_subset_fullImage _ _)
    exact (sub_le_sub_left (Nat.cast_le.mpr hsub) _).trans (hloss v (by omega))
  · intro v hv
    have hv' : v.length ≤ w.length + horizon n R + path n R := by exact_mod_cast hv
    exact hloss _ (by omega)

end Cerny.Phase.Scales.Sizes
