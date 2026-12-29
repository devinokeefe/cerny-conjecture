module

public import Cerny.ChartAmplify
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Case B, Part 6.1. The insertion scale

Write p = 2−20θ and σ = θ/16. Use i = floor(n^(p−1−2σ)) stages,
insertion length floor(n^(1+σ)), and ε = n^(−σ). The rate assumption
bounds the log of the number of maps by n^(p−1−8σ).
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {n : ℕ} {p s θ : ℝ}

theorem insertion_parameters (hn : 2 ≤ (n : ℝ)) (hs : 0 ≤ s)
    (hp : 0 ≤ p - 1 - 2 * s)
    (hbig : 32 < (n : ℝ) ^ (4 * s)) :
    ∃ i : ℕ, i * ⌊(n : ℝ) ^ (1 + s)⌋₊ ≤ ⌊(n : ℝ) ^ p⌋₊ ∧
      (n : ℝ) ^ (p - 1 - 8 * s) < i * (((n : ℝ) ^ (-s)) ^ 2 / 16) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  let X := (n : ℝ) ^ (p - 1 - 2 * s)
  have hx : 1 ≤ X := Real.one_le_rpow hn1 hp
  have hfloor : X / 2 ≤ (⌊X⌋₊ : ℝ) := by
    rcases le_total X 2 with h | h
    · have hi : (1 : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast (show 1 ≤ ⌊X⌋₊ from Nat.le_floor (by simpa using hx))
      linarith
    linarith only [h, Nat.lt_floor_add_one X]
  refine ⟨⌊X⌋₊, ?_, ?_⟩
  · apply Nat.le_floor
    rw [Nat.cast_mul]
    apply (mul_le_mul (Nat.floor_le (zero_le_one.trans hx))
      (Nat.floor_le (show 0 ≤ (n : ℝ) ^ (1 + s) by positivity))
      (Nat.cast_nonneg _) (zero_le_one.trans hx)).trans
    unfold X
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hs])
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hfloor (by positivity))
  calc
    _ < (n : ℝ) ^ (p - 1 - 8 * s) * ((n : ℝ) ^ (4 * s) / 32) :=
      lt_mul_of_one_lt_right (by positivity) (by linarith only [hbig])
    _ = X / 2 * (((n : ℝ) ^ (-s)) ^ 2 / 16) := by
      unfold X
      rw [← mul_div_assoc, ← Real.rpow_add hn0,
        ← Real.rpow_mul_natCast hn0.le, div_mul_div_comm, ← Real.rpow_add hn0]
      push_cast
      ring_nf

theorem lowGrowth_insertion {α : Type*} {A : DFA α (Fin n)} (hg : A.LowGrowthAt θ)
    (hn : 2 ≤ (n : ℝ)) (hθ : 0 ≤ θ) (ht : θ ≤ 1 / 100000)
    (hbig : 32 < (n : ℝ) ^ (4 * (θ / 16))) :
    WholeInsertion A ⌊(n : ℝ) ^ (2 - 20 * θ)⌋₊
      ⌊(n : ℝ) ^ (1 + θ / 16)⌋₊ ((n : ℝ) ^ (-(θ / 16))) := by
  obtain ⟨i, hfit, hgain⟩ := insertion_parameters
    (p := 2 - 20 * θ) hn (by positivity) (by linarith only [ht]) hbig
  apply wholeInsertion_of_growth hfit (by positivity)
  rw [show 2 - 20 * θ - 1 - 8 * (θ / 16) = 2 - 20 * θ - 1 - θ / 2 by ring] at hgain
  exact lt_of_le_of_lt hg hgain

end Cerny.Chart
