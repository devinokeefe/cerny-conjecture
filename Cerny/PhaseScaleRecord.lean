module

public import Cerny.PhaseScaleLaw

/-!
# B.4. Bounds for the total cost of the prior
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Scales.Sizes

variable {n j : ℕ} {r R E : ℝ} (h : Sizes n r R)

include h

lemma tolerance_mul : (n : ℝ) * tolerance n ≤ 1 := by
  have hn := h.npos
  rw [tolerance, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  nlinarith [h.n1]

lemma cost_mul : (n : ℝ) * slopeCost n r R = r ^ 2 * R ^ 32 :=
  mul_div_cancel₀ _ h.npos.ne'

/-- B.4.53. The accumulated cost of translations. -/
theorem translation_le (hE : 0 ≤ E) (hE' : E ≤ r) :
    (n : ℝ) * translatedBudget (priorLevels r) E (tolerance n) (slopeCost n r R)
      ≤ r ^ 9 * R ^ 32 := by
  have hr := h.rpos
  have hR := h.Rpos
  have he := pow_le_pow_left₀ hE hE' 2
  have hs := h.cost_nonneg
  have ht := h.tolerance_pos
  have h₁ : 1 ≤ r ^ 4 * R ^ 32 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.r1) (one_le_pow₀ h.R1)
  calc
    _ = gridSize (priorLevels r) * (2 * ((n:ℝ) * tolerance n) +
        6144 * ((n : ℝ) * slopeCost n r R) * E ^ 2) := by unfold translatedBudget; ring
    _ ≤ r ^ 4 * (2 * (r ^ 4 * R ^ 32) + 6144 * (r ^ 2 * R ^ 32) * r ^ 2) := by
      rw [h.cost_mul]
      have he' := h.tolerance_mul.trans h₁
      have hg := h.grid_le
      gcongr
    _ = 6146 * (r ^ 8 * R ^ 32) := by ring
    _ ≤ r * (r ^ 8 * R ^ 32) := mul_le_mul_of_nonneg_right (by linarith [h.minor])
      (by positivity)
    _ = _ := by ring

lemma translation_more (hE : 0 ≤ E) (hE' : E ≤ r) :
    (n + 1 : ℝ) * translatedBudget (priorLevels r) E (tolerance n) (slopeCost n r R)
      ≤ 2 * (r ^ 9 * R ^ 32) := by
  have hs := h.cost_nonneg
  have ht := h.tolerance_pos
  have hg := gridSize_pos (priorLevels r)
  calc
    _ ≤ (2 * n : ℝ) * translatedBudget (priorLevels r) E (tolerance n)
      (slopeCost n r R) := mul_le_mul_of_nonneg_right (by linarith [h.n1])
        (by unfold translatedBudget; positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.translation_le hE hE') (by norm_num)

/-- B.4.54. The upper bound on useful displacement events. -/
theorem record_le (hE : 0 ≤ E) (hE' : E ≤ r) :
    recordBudget n (priorLevels r) E (tolerance n) (slopeCost n r R)
      ≤ r ^ 12 * R ^ 32 := by
  let T := r ^ 9 * R ^ 32
  let u := translatedBudget (priorLevels r) E (tolerance n) (slopeCost n r R)
  have hr := h.rpos
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.r1)
    (one_le_pow₀ h.R1)
  have ht := le_mul_of_one_le_left (by linarith : 0 ≤ T) (one_le_pow₀ h.r1 : 1 ≤ r ^ 2)
  have he : E ^ 2 ≤ T := (pow_le_pow_left₀ hE hE' 2).trans
    ((pow_le_pow_right₀ h.r1 (by decide : 2 ≤ 9)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.R1)))
  have hc : 4 * (3904 * E ^ 2) + 196 * (n + 1 : ℝ) * u ≤ 16008 * T := by
    linarith [show (n+1:ℝ) * u ≤ 2 * T from h.translation_more hE hE']
  have ha : (priorLevels r : ℝ) ≤ r ^ 2 := by linarith [h.levels_le]
  have hb := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (priorLevels r))
  have hd := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ 16008 * T)
  calc
    _ ≤ 32026 * (r ^ 2 * T) := by
      change 2 * (1 + 4 * (n:ℝ) * u + priorLevels r *
        (4 * (3904 * E ^ 2) + 196 * (n + 1 : ℝ) * u)) ≤ _
      linarith [show (n:ℝ) * u ≤ T from h.translation_le hE hE']
    _ ≤ r * (r ^ 2 * T) := mul_le_mul_of_nonneg_right (by linarith [h.minor])
      (by linarith)
    _ = _ := by unfold T; ring

end Cerny.Phase.Scales.Sizes
