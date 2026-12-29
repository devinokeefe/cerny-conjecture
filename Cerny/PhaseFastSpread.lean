module

public import Cerny.PhaseFastWidth
public import Cerny.RecordsRouteMixer
public import Cerny.RowanEntropy

/-!
# Fast pair mixing, 5. Marginal estimates at a fixed terminal map
-/

@[expose] public section
noncomputable section

namespace Cerny.FastPair

open Finset

variable {σ ι Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    {A : DFA ι σ} {R : Finset σ} {q K : ℕ} {d : FiniteLaw Ω}
    {W : Ω → List ι} {ρ : ℝ}

/-- FP5.1. The mixing error pays at most one extra lost label.
The terminal word is fixed throughout the test average. -/
theorem spread (hm : Mixer A d W ρ) (hr : R.Nonempty)
    (hR : Fintype.card σ ≤ R.card * K) (he : (R.card : ℝ) * ρ ≤ 1)
    (hq : q^3 ≤ Fintype.card σ) (h₁ : 1 ≤ q)
    (v : List ι) (hl : ∀ i, R.card - (A.act R (W i ++ v)).card ≤ q)
    (x : σ) (h : σ → ℕ) (hb : ∀ y, h y ≤ q^2) (ht : ∑ y, h y ≤ Fintype.card σ) :
    d.mean (fun i => (h (A.evalFrom x (W i ++ v)) : ℝ)) ≤ 3 * K := by
  let f : σ → ℝ := fun y => h (A.evalFrom y v)
  let p := FiniteLaw.uniformOn R hr
  have hr' : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hr)
  have hf (y : σ) : |f y| ≤ (q : ℝ)^2 := by
    rw [abs_of_nonneg (show 0 ≤ f y from Nat.cast_nonneg _)]
    change (↑(h (A.evalFrom y v)) : ℝ) ≤ _
    exact_mod_cast hb _
  have hmix := (le_abs_self _).trans ((Rowan.abs_mean_le_lone _ _ hf).trans
    (mul_le_mul_of_nonneg_left (hm.one_to_law x p) (sq_nonneg _)))
  rw [FiniteLaw.mean_mixture] at hmix
  simp only [outputLaw, FiniteLaw.mean_transport] at hmix
  have hAvg : p.mean (fun y => d.mean (fun i => f (A.evalFrom y (W i)))) ≤
      2 * (K : ℝ) := by
    rw [p.mean_comm d (fun y i => f (A.evalFrom y (W i)))]
    apply d.mean_le
    intro i
    unfold p
    rw [FiniteLaw.mean_uniformOn,
      inv_mul_le_iff₀ hr']
    have hh := (score_sum A R (W i ++ v) h hb ht (hl i) hq).trans
      (Nat.mul_le_mul_left 2 hR)
    have hh' : (∑ y ∈ R, (h (A.evalFrom y (W i ++ v)) : ℝ)) ≤
        2 * ((R.card : ℝ) * K) := by exact_mod_cast hh
    simp only [DFA.evalFrom_of_append] at hh'
    exact hh'.trans_eq (by ring)
  have hε : (q : ℝ)^2 * ρ ≤ K := by
    apply le_of_mul_le_mul_left _ hr'
    rw [← mul_assoc, mul_comm (R.card : ℝ), mul_assoc]
    apply (mul_le_of_le_one_right (sq_nonneg _) he).trans
    exact_mod_cast ((Nat.pow_le_pow_right h₁ (by decide : 2 ≤ 3)).trans (hq.trans hR))
  simp only [DFA.evalFrom_of_append]
  change d.mean (fun i => f (A.evalFrom x (W i))) ≤ _
  linarith only [hmix, hAvg, hε]

end Cerny.FastPair
