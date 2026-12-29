module

public import Cerny.RecordsCalibrationLimit
public import Cerny.S2Lift

/-!
# S2. A single initial discard fraction for all target errors
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny.Stat

namespace Floor

/-- S2.30. Positive slack for both a fixed lower bound and a
target probability as close to r as requested. -/
theorem choose_tau {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 4 * (r / 16) < r * (1 - τ) - τ ∧
      r - ε < r * (1 - τ) - τ ∧ ∃ K₀ : ℕ, 4 ≤ (K₀ : ℝ) * τ := by
  let τ := min 1 (min (r / 2) (ε / 2) / (r + 1))
  have ht : 0 < τ := by unfold τ; positivity
  have h := (le_div_iff₀ (show 0 < r + 1 by positivity)).mp
    (show τ ≤ min (r / 2) (ε / 2) / (r + 1) from min_le_right _ _)
  refine ⟨τ, ht, min_le_left _ _, ?_, ?_, ?_⟩
  · linarith only [hr, h.trans (min_le_left _ _)]
  · linarith only [he, h.trans (min_le_right _ _)]
  · obtain ⟨k, hk⟩ := exists_nat_gt (4 / τ)
    exact ⟨k, ((div_lt_iff₀ ht).mp hk).le⟩

theorem discard_estimate {κ n τ q m : ℝ} (hκ : 0 < κ) (hn : 1 ≤ n)
    (ht : τ ≤ 1) (hq : 0 < q) (hm : 0 ≤ m) :
    κ * n * (((1 + τ) / q) / m + n ^ (-12:ℝ)) ≤
      κ * ((2 / q) / (m / n) + 1) := by
  rw [mul_assoc, mul_add n]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  apply add_le_add
  · rw [div_div_eq_mul_div, mul_comm (2 / q), mul_div_assoc' n]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (by linarith only [ht]) hq.le) (by linarith)) hm
  · have hn₀ : 0 < n := by linarith
    apply le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (show (-12 : ℝ) ≤ -1 by norm_num)) hn₀.le)
    rw [Real.rpow_neg hn₀.le, Real.rpow_one, mul_inv_cancel₀ hn₀.ne']

end Floor

namespace Certificate

universe u

variable {S : Sequence.{u}} {α δ x P y : ℝ} {F : Family S α δ x}
    {L : (i : ℕ) → List (List (S.Letter i))} (z : Certificate F P y L)

include z

/-- S2.31. Fix the discard and degree scales before taking τ small.
The initial graph can therefore be chosen independently of ε. -/
theorem floor {j : ℕ} (hj : 1 ≤ j) (hx : x = (j : ℝ) * y) :
    ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (τ : ℝ) (K₀ : ℕ), 0 < τ ∧ 4 ≤ (K₀ : ℝ) * τ ∧
        ∀ᶠ i in atTop,
          let w := F.chart i
          let q := w.relativeRank (L i)
          0 < q ∧ 4 * a ≤ q * (1 - τ) - τ ∧
          1 / (j : ℝ) - ε ≤ q * (1 - τ) - τ ∧
          κ * S.n i * (((1 + τ) / q) / (S.A i).rank w.B +
            (S.n i : ℝ)^(-12 : ℝ)) ≤ a := by
  let r := 1 / (j : ℝ)
  let a := r / 16
  let κ := a / (2 / r / x + 2)
  have hr : 0 < r := div_pos one_pos (by exact_mod_cast hj)
  have ha : 0 < a := by unfold a; positivity
  have hx' := F.positive
  have hκ : 0 < κ := by unfold κ; positivity
  have hl : κ * (2 / r / x + 1) < a := by
    have he : κ * (2 / r / x + 2) = a :=
      div_mul_cancel₀ a (by positivity)
    linarith only [he, hκ]
  have hy := z.positive
  have hr' : y / x = r := by
    rw [hx]
    unfold r
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    field_simp
  have hq : Tendsto (fun i => (F.chart i).relativeRank (L i)) atTop (𝓝 r) := by
    rw [← hr']
    exact z.ratio
  have h₀ := (((tendsto_const_nhds (x := (2:ℝ))).div hq hr.ne').div
    F.density hx'.ne').add_const 1
  have h₁ := (h₀.const_mul κ).eventually (gt_mem_nhds hl)
  refine ⟨a, κ, ha, hκ, ?_⟩
  intro ε he
  obtain ⟨τ, ht, ht', hb, hc, K₀, hk⟩ := Floor.choose_tau hr he
  refine ⟨τ, K₀, ht, hk, ?_⟩
  have h₂ := (hq.mul_const (1 - τ)).sub_const τ
  filter_upwards [h₁, hq.eventually (lt_mem_nhds hr), h₂.eventually (lt_mem_nhds hb),
    h₂.eventually (lt_mem_nhds hc)] with i hi hiq hib hic
  exact ⟨hiq, hib.le, hic.le,
    (Floor.discard_estimate hκ (S.real_size_one i) ht' hiq (Nat.cast_nonneg _)).trans hi.le⟩

end Certificate

end Cerny.Stat
