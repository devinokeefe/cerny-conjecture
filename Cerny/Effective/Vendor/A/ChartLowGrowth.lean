module

public import Cerny.ChartLowGrowth

/-!
# Case B, Part 6.1. Insertion and mixing from low growth

Modified copy of `Cerny/ChartLowGrowth.lean`: `eventually_lowGrowth_laws` becomes
`lowGrowth_laws_at`. The step count `k` is fixed as `growthSteps θmin = ⌊24/(θmin/16)⌋ + 1`
(his `exists_nat_gt`), and the four size conditions become hypotheses.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Chart

open Cerny Cerny.Chart

universe u

variable {n : ℕ} {δ : ℝ}

/-- The step count of `Cerny.Chart.eventually_lowGrowth_laws`. -/
def growthSteps (θmin : ℝ) : ℕ := ⌊24 / (θmin / 16)⌋₊ + 1

theorem lowGrowth_laws_at {θmin : ℝ} (hδ : 0 < δ) (hmin : 0 < θmin) (hn : 2 ≤ n)
    (hbig : 32 < (n : ℝ) ^ (θmin / 16 / 2))
    (hcost : (growthSteps θmin : ℝ) ≤ (n : ℝ) ^ (θmin / 16 / 2))
    (hgain : 2 / δ ≤ (n : ℝ) ^ (θmin / 16 / 2)) :
    ∀ (α : Type u) (A : DFA α (Fin n)) (R : Finset (Fin n)),
      A.StronglyConnected → δ * n ≤ (R.card : ℝ) →
      ∀ θ : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
      A.Protected R ⌊(n : ℝ) ^ (2 - 20 * θ)⌋₊ →
      WholeInsertion A ⌊(n : ℝ) ^ (2 - 20 * θ)⌋₊
        ⌊(n : ℝ) ^ (1 + θ / 16)⌋₊ ((n : ℝ) ^ (-(θ / 16))) ∧
      HasMixer A ⌊(n : ℝ) ^ (2 - 20 * θ + 2 * (θ / 16))⌋₊ ((n : ℝ) ^ (-12 : ℝ)) := by
  have hs : 0 < θmin / 16 := by positivity
  let k := growthSteps θmin
  have hk : 24 / (θmin / 16) < k := by
    unfold k growthSteps; push_cast; exact Nat.lt_floor_add_one _
  have hk' := (div_lt_iff₀ hs).mp hk
  have hkpos : 1 ≤ k := Nat.cast_pos.mp ((show 0 < 24 / (θmin / 16) by positivity).trans hk)
  intro α A R hc hd θ ht ht' hg hp
  have hn2 : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hθ := hmin.trans_le ht
  have hmono := Real.rpow_le_rpow_of_exponent_le hn1
    (show θmin / 16 / 2 ≤ θ / 16 / 2 by linarith)
  have hl := lowGrowth_insertion hg hn2 hθ.le ht'
    (hbig.trans_le (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)))
  have hsteps : 24 ≤ k * (θ / 16) := hk'.le.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ht (by norm_num)) (Nat.cast_nonneg k))
  obtain ⟨hL, hT, hε, hmix⟩ := amplification_parameters hn1 (by positivity) hsteps
    (hcost.trans hmono) (hgain.trans hmono) (2 - 20 * θ)
  have hbase := (hl.hasMixer hc hL hδ hp hd).mono le_rfl hε
  exact ⟨hl, (hbase.pow hkpos).mono hT hmix⟩

end Cerny.Effective.Chart
