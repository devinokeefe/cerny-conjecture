module

public import Cerny.PhaseDiffuseScale

/-!
# G18. Power margins for the entropy and counting arguments
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse.Box

open Real (log exp)

variable {n k : ℕ} {x : ℝ} (h : Box n k x)
include h

theorem entropy_time : log n + 1 < (depth x : ℝ) * (peak x)^2 := by
  have hp := h.xpos
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (x^18)) (sq_nonneg _))
  rw [show x^18 * (peak x)^2 = x^2 by unfold peak; field_simp]
  linarith only [h.log_bound, h.big, le_self_pow₀ h.xone (by decide : (2:ℕ) ≠ 0)]

theorem travel_le : travel n k (peak x) ≤ (n:ℝ)/x^6 := by
  have hp := h.xpos
  unfold travel peak
  have hx : 4 * (k:ℝ)^2 ≤ x^2 := by
    apply (mul_le_mul_of_nonneg_left h.bound (by norm_num : (0:ℝ) ≤ 4)).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.big]) hp.le
  calc
    _ = 4 * (k:ℝ)^2 * ((n:ℝ)/x^8) := by ring
    _ ≤ x^2 * ((n:ℝ)/x^8) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by field_simp

theorem wrong : (samples n x:ℝ) * (travel n k (peak x) / (n * peak x)) <
    (edges n x:ℝ) / 2 := by
  have hp := h.xpos
  have hn := h.npos
  have hh : 0 ≤ travel n k (peak x) := by have := h.peak_pos; unfold travel; positivity
  have hy := h.peak_pos
  calc
    _ ≤ 2 * ((n:ℝ)/x^5) * ((n/x^6)/(n * peak x)) :=
      mul_le_mul h.samples_up (div_le_div_of_nonneg_right h.travel_le (by positivity))
        (by positivity) (by positivity)
    _ < ((n:ℝ)/x^2) / 2 := by
      unfold peak
      field_simp
      linarith only [h.big]
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.le_ceil _) (by norm_num)

theorem separated : (n:ℝ)^2 * exp (-(samples n x:ℝ) * (tol x / (n * peak x))) ≤ 1/2 := by
  have hn := h.npos
  have hx := h.xpos
  have hm : log (2 * (n:ℝ)^2) ≤ x := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith only [h.log_bound, h.big, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht : x ≤ (samples n x:ℝ) * (tol x / (n * peak x)) := by
    have hh := h.tol_pos
    have hp := h.peak_pos
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil ((n:ℝ) / x^5))
      (show 0 ≤ tol x / (n * peak x) by positivity))
    unfold tol peak
    exact (by field_simp : x = (n:ℝ) / x^5 * ((1/x^2)/(n * (1/x^8)))).le
  have he := (Real.log_le_iff_le_exp (by positivity : 0 < 2 * (n:ℝ)^2)).mp (hm.trans ht)
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [he]

theorem inexpensive : (5*samples n x + 3*(5*edges n x) : ℕ) * log n ≤ (n:ℝ)/x := by
  have hs := h.samples_up.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left h.npos.le (pow_pos h.xpos _)
      (pow_le_pow_right₀ h.xone (by decide : 2 ≤ 5))) (by norm_num))
  have hp := h.xpos
  have hc : (↑(5*samples n x + 3*(5*edges n x) : ℕ):ℝ) ≤ 40 * ((n:ℝ)/x^2) := by
    push_cast
    linarith only [hs, h.edges_up]
  have hl : log n ≤ x/40 := by linarith only [h.log_bound, h.big]
  exact (mul_le_mul hc hl (Real.log_nonneg h.n_one) (by positivity)).trans_eq (by field_simp)

variable {D : ℕ}

theorem lost_cost (hd : (D:ℝ) ≤ (n:ℝ)/x^48) :
    (deletions (depth x) D : ℝ) ≤ (n:ℝ)/x^28 := by
  have hp := h.xpos
  have he : (depth x:ℝ) + 1 ≤ 3 * x^18 := by
    linarith only [h.depth_up, show 1 ≤ x^18 from one_le_pow₀ h.xone]
  calc
    _ = ((depth x:ℝ)+1) * (2*D) := by unfold deletions; push_cast; ring
    _ ≤ 3 * x^18 * (2 * ((n:ℝ)/x^48)) := by gcongr
    _ ≤ (n:ℝ)/x^28 := by
      have hn := h.npos
      have hh : 6 ≤ x^2 := by
        linarith only [h.big, le_self_pow₀ h.xone (by decide : (2:ℕ) ≠ 0)]
      field_simp
      linarith only [hh]

theorem lost_upper (hd : (D:ℝ) ≤ (n:ℝ)/x^48) :
    (k:ℝ) * deletions (depth x) D ≤ (n:ℝ)/x := by
  have hp := h.xpos
  have hq := (h.lost_cost hd).trans (div_le_div_of_nonneg_left
    h.npos.le (pow_pos hp _) (pow_le_pow_right₀ h.xone (by decide : 2 ≤ 28)))
  exact (mul_le_mul h.k_bound hq (Nat.cast_nonneg _) hp.le).trans_eq (by field_simp)

theorem omitted (hd : (D:ℝ) ≤ (n:ℝ)/x^48) :
    2 * ((k:ℝ)^2 * deletions (depth x) D) / tol x ≤ 2 * ((n:ℝ)/x^2) := by
  have hp := h.xpos
  have hq := (h.lost_cost hd).trans (div_le_div_of_nonneg_left
    h.npos.le (pow_pos hp _) (pow_le_pow_right₀ h.xone (by decide : 5 ≤ 28)))
  have ht := h.tol_pos
  calc
    _ ≤ 2 * (x * (n/x^5)) / tol x := by have := h.bound; gcongr
    _ = _ := by unfold tol; field_simp

theorem ratio_error (hd : (D:ℝ) ≤ (n:ℝ)/x^48) :
    2 * (D + travel n k (peak x) / tol x) / edges n x ≤ 4 * tol x := by
  have hp := h.xpos
  have hn := h.npos
  have hq := hd.trans (div_le_div_of_nonneg_left
    hn.le (pow_pos hp _) (pow_le_pow_right₀ h.xone (by decide : 4 ≤ 48)))
  have ht := h.tol_pos
  have he : (n:ℝ)/x^2 ≤ edges n x := Nat.le_ceil _
  calc
    _ ≤ 2 * ((n:ℝ)/x^4 + (n/x^6) / tol x) / (n/x^2) := by
      have := h.travel_le
      gcongr
    _ = _ := by unfold tol; field_simp; ring

theorem tube (hd : (D:ℝ) ≤ (n:ℝ)/x^48) :
    (n:ℝ) * ((n:ℝ)^(-12:ℝ) + peak x +
      2 * (D + travel n k (peak x) / tol x) / edges n x) + 2 * D +
      2 * ((k:ℝ)^2 * deletions (depth x) D) / tol x ≤ (n:ℝ)/x := by
  have hp := h.xpos
  have hn := h.npos
  have hq := hd.trans (div_le_div_of_nonneg_left
    hn.le (pow_pos hp _) (pow_le_pow_right₀ h.xone (by decide : 2 ≤ 48)))
  have he : (n:ℝ)^(-12:ℝ) + peak x +
      2 * (D + travel n k (peak x) / tol x) / edges n x ≤ 6 * tol x := by
    linarith only [h.rho, h.peak_tol, h.ratio_error hd]
  apply le_trans (b := 10 * ((n:ℝ)/x^2))
  · have h' := mul_le_mul_of_nonneg_left he hn.le
    rw [show (n:ℝ) * (6 * tol x) = 6 * (n / x^2) by unfold tol; ring] at h'
    linarith only [h.omitted hd, h', hq]
  field_simp
  linarith only [h.big]

end Cerny.Diffuse.Box
