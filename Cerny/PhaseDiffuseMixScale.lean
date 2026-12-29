module

public import Cerny.PhaseDiffusePowers
public import Cerny.PhaseDiffuseMix

/-!
# G20. Calibrating the list length and tolerance for the sparse tests
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse.Box

open Stat Rowan

variable {n k m D H U : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {w : List ι} {F : Draw ι} {x ξ : ℝ} (h : Box n k x)
include h

theorem sparse_size (hξ : x^21 ≤ (n:ℝ)^ξ) :
    slots x * depth x ≤ powerBudget n ξ := by
  apply Nat.le_floor
  rw [Nat.cast_mul]
  have hp := h.xpos
  apply (mul_le_mul h.slots_up h.depth_up (Nat.cast_nonneg _) (by positivity)).trans
  apply le_trans _ hξ
  have he : 4 ≤ x := by linarith only [h.big]
  calc
    _ = 4 * x^20 := by ring
    _ ≤ x * x^20 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := (pow_succ' x 20).symm

theorem sparse_peak (hξ : x^21 ≤ (n:ℝ)^ξ) (hd : (D:ℝ) ≤ (n:ℝ)/x^48)
    (hm : (n:ℝ)/x ≤ m) :
    (n:ℝ)^(-ξ) + ((n:ℝ)^(-12:ℝ) +
      (2 * D + (n / (depth x : ℝ) + D)) / m) ≤ peak x := by
  have hp := h.xpos
  have hn := h.npos
  have ha : (n:ℝ)^(-ξ) ≤ 1 / x^17 := by
    rw [Real.rpow_neg hn.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_right₀ h.xone (by decide : 17 ≤ 21)).trans hξ)
  have hb : (n:ℝ)^(-12:ℝ) ≤ 1 / x^17 := by
    rw [Real.rpow_neg hn.le, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    apply (h.power (by decide : 17 ≤ 48)).trans
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le h.n_one (by norm_num : (1:ℝ) ≤ 12))
  have hx : (D:ℝ) ≤ n/x^18 := hd.trans (div_le_div_of_nonneg_left
    hn.le (pow_pos hp _) (pow_le_pow_right₀ h.xone (by decide)))
  have hc : x^18 ≤ (depth x:ℝ) := Nat.le_ceil _
  have hu : (2 * D + (n / (depth x : ℝ) + D)) / m ≤ 4 / x^17 := by
    calc
      _ ≤ (2 * ((n:ℝ)/x^18) + (n/x^18 + n/x^18)) / (n/x) := by gcongr
      _ = _ := by field_simp; ring
  apply le_trans (b := 6/x^17)
  · exact (add_le_add ha (add_le_add hb hu)).trans_eq (by ring)
  unfold peak
  have he : 6 ≤ x^9 := by
    linarith only [h.big, le_self_pow₀ h.xone (by decide : (9:ℕ) ≠ 0)]
  field_simp
  exact he

theorem mixer (hξ : x^21 ≤ (n:ℝ)^ξ) (hd : (D:ℝ) ≤ (n:ℝ)/x^48)
    (hm : (n:ℝ)/x ≤ A.rank w) (h₀ : HasMixer A U ((n:ℝ)^(-12:ℝ)))
    (hw : w.length ≤ U) (hf : ∀ i, (F.word i).length ≤ U)
    (hu : 4 * U ≤ H)
    (hl : ∀ v : List ι, v.length ≤ H →
      (A.fullImage w).card - (A.act (A.fullImage w) v).card ≤ D)
    (hs : SparseLaw A F.law F.word (powerBudget n ξ) ((n:ℝ)^(-ξ))) :
    ∃ G : Draw ι, Route A (A.fullImage w) G H D ((n:ℝ)^(-12:ℝ)) ∧
      thinOn A (A.fullImage w) G (slots x) (peak x) := by
  have hsmall : SparseLaw A F.law F.word (slots x * depth x) ((n:ℝ)^(-ξ)) :=
    fun a b V hv => hs a b V (fun i => (hv i).trans (h.sparse_size hξ))
  have hc : 0 < depth x := Nat.ceil_pos.mpr (pow_pos h.xpos _)
  obtain ⟨G,g,ht⟩ := sparse_route h₀ hw hf hu hl hc hsmall
  exact ⟨G, g, fun a ha b hb V hv =>
    (ht a ha b hb V hv).trans (h.sparse_peak hξ hd hm)⟩

end Cerny.Diffuse.Box
