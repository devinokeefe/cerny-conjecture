module

public import Cerny.ChartScale

/-!
# Case B, Part 6.1. Uniform mixing and insertion

At every admissible exponent θ the low-growth hypothesis gives two
independent short laws for insertion and a one-state mixer through
floor(n^(2−20θ+2σ)), with σ = θ/16. All cutoffs are chosen from the
density and the lower endpoint of the θ range.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Chart

universe u

variable {n k : ℕ} {δ p s θ : ℝ}

theorem amplification_parameters (hn : 1 ≤ (n : ℝ)) (hs : 0 ≤ s)
    (hk : 24 ≤ k * s) (hcost : (k : ℝ) ≤ (n : ℝ) ^ (s / 2))
    (hgain : 2 / δ ≤ (n : ℝ) ^ (s / 2)) (p : ℝ) :
    n ≤ ⌊(n : ℝ) ^ (1 + s)⌋₊ ∧
    k * ⌊(n : ℝ) ^ p⌋₊ ≤ ⌊(n : ℝ) ^ (p + 2 * s)⌋₊ ∧
    2 * ((n : ℝ) ^ (-s)) / δ ≤ (n : ℝ) ^ (-(s / 2)) ∧
    ((n : ℝ) ^ (-(s / 2))) ^ k ≤ (n : ℝ) ^ (-12 : ℝ) := by
  have hn' := zero_lt_one.trans_le hn
  refine ⟨Nat.le_floor ?_, Nat.le_floor ?_, ?_, ?_⟩
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (le_add_of_nonneg_right hs : (1 : ℝ) ≤ 1 + s)
  · rw [Nat.cast_mul]
    apply (mul_le_mul hcost (Nat.floor_le (show 0 ≤ (n : ℝ) ^ p by positivity))
      (Nat.cast_nonneg _) (by positivity)).trans
    rw [← Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  · rw [← div_mul_eq_mul_div]
    apply (mul_le_mul_of_nonneg_right hgain (show (0 : ℝ) ≤ (n : ℝ) ^ (-s) by positivity)).trans_eq
    rw [← Real.rpow_add hn', show s / 2 + -s = -(s / 2) by ring]
  rw [← Real.rpow_mul_natCast hn'.le]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hk])

/-- Both conclusions come from the same hypotheses, without any
growth-rate assumption other than LowGrowthAt. -/
theorem eventually_lowGrowth_laws {θmin : ℝ} (hδ : 0 < δ) (hmin : 0 < θmin) :
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type u) (A : DFA α (Fin n)) (R : Finset (Fin n)),
      A.StronglyConnected → δ * n ≤ (R.card : ℝ) →
      ∀ θ : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
      A.Protected R ⌊(n : ℝ) ^ (2 - 20 * θ)⌋₊ →
      WholeInsertion A ⌊(n : ℝ) ^ (2 - 20 * θ)⌋₊
        ⌊(n : ℝ) ^ (1 + θ / 16)⌋₊ ((n : ℝ) ^ (-(θ / 16))) ∧
      HasMixer A ⌊(n : ℝ) ^ (2 - 20 * θ + 2 * (θ / 16))⌋₊ ((n : ℝ) ^ (-12 : ℝ)) := by
  have hs : 0 < θmin / 16 := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (24 / (θmin / 16))
  have hk' := (div_lt_iff₀ hs).mp hk
  have hkpos : 1 ≤ k := Nat.cast_pos.mp ((show 0 < 24 / (θmin / 16) by positivity).trans hk)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (θmin / 16 / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hs)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlim.eventually (eventually_gt_atTop 32),
    hlim.eventually (eventually_ge_atTop (k : ℝ)),
    hlim.eventually (eventually_ge_atTop (2 / δ))] with n hn hbig hcost hgain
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

end Cerny.Chart
