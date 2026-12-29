module

public import Cerny.PhaseRowanWrong

/-!
# Rowan. Uniform error accounting for arbitrary stopped priors
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan.Readout

open Stat

variable {n C B k K : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y V T : Finset (Fin n)} {p : Fin n → ℝ} {G : Draw ι} {w : List ι}
    {α b p₀ ρ R u : ℝ} (z : Readout A Y V p G w T C B k K α b p₀ ρ R)

include z

/-- R3.4. The bound depends on a stopped word only through its length.
Averaging will therefore require only the mean duration. -/
theorem wrong {v : List ι} {Z : Fin n → ℕ} (h : Rounded (A.pushRow v p) k u Z)
    (hu : 0 ≤ u) (hs : 100 * (k : ℝ) * u ≤ 1) (g : List ι) :
    G.law.mean (fun i => ∑ x ∈ T, flag (read A (g ++ G.word i ++ w) Z x ≠ k)) ≤
      (R + 2) * (p₀ * (v.length + g.length + (C : ℝ)) + ρ) := by
  have hstep (i : G.Ω) := wrong_le A T z.count z.ratio hu hs h (g ++ G.word i ++ w)
  apply (G.law.mean_mono hstep).trans
  rw [G.law.mean_add, G.law.mean_const]
  rw [add_mul]
  apply add_le_add
  · have ht := z.tested (v ++ g)
    rw [List.length_append, Nat.cast_add] at ht
    simpa only [far, List.append_assoc, DFA.pushRow_append] using ht
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have := mul_nonneg z.slope (Nat.cast_nonneg (α := ℝ) g.length)
    linarith only [this, z.excess v]

variable {Ω : Type*} [Fintype Ω]

theorem wrong_mean (d : FiniteLaw Ω) (v : Ω → List ι) (ℓ : Ω → ℕ)
    (Z : Ω → Fin n → ℕ) (h : ∀ i, Rounded (A.pushRow (v i) p) k u (Z i))
    (hv : ∀ i, (v i).length ≤ C * ℓ i) (hu : 0 ≤ u)
    (hs : 100 * (k : ℝ) * u ≤ 1) (g : List ι) (hg : g.length ≤ B) :
    G.law.mean (fun i => ∑ x ∈ T,
      d.prob (fun j => read A (g ++ G.word i ++ w) (Z j) x ≠ k)) ≤
      (R + 2) * (p₀ * (C * (1 + d.mean (fun j => (ℓ j : ℝ))) + B) + ρ) := by
  have he := d.mean_mono (fun i => z.wrong (h i) hu hs g)
  rw [d.mean_comm] at he
  simp_rw [d.mean_sum] at he
  apply he.trans
  simp only [FiniteLaw.mean_add, FiniteLaw.mean_const, FiniteLaw.mul_mean]
  have hm : d.mean (fun i => ((v i).length : ℝ)) ≤ C * d.mean (fun j => (ℓ j : ℝ)) := by
    rw [← d.mul_mean]
    exact d.mean_mono fun i => by exact_mod_cast hv i
  have hr : 0 ≤ R + 2 := by linarith only [z.constant]
  apply mul_le_mul_of_nonneg_left _ hr
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ z.slope
  linarith only [hm, (Nat.cast_le.mpr hg : (g.length : ℝ) ≤ B)]

end Cerny.Rowan.Readout
