module

public import Cerny.ChartCap

/-!
# Case B, Part 6.3. Bad return labels are uniformly rare

A label with return mass below the threshold consumes at least
τ / 2 times its own mass in the full discrepancy. Comparison with
the law of a single input then suffices for the trajectory lemma.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {σ : Type*} [Fintype σ]

theorem prob_compare (p q : FiniteLaw σ) (B : σ → Prop) :
    p.prob B ≤ p.lone q + q.prob B := by
  simp only [FiniteLaw.prob, FiniteLaw.mean, FiniteLaw.lone, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : B i
  · rw [flag_of_true h, mul_one, mul_one]
    exact sub_le_iff_le_add.mp (le_abs_self _)
  · rw [flag_of_false h, mul_zero, mul_zero, add_zero]
    exact abs_nonneg _

private theorem low_mass {t k u b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hk : 1 ≤ k)
    (hu : 0 ≤ u) (hb : b = 0 ∨ b = 1) :
    t * (u * flag (k * u < 1 - t)) ≤ |k * u - b| := by
  by_cases h : k * u < 1 - t
  · rw [flag_of_true h, mul_one]
    have hu' : u ≤ k * u := le_mul_of_one_le_left hu hk
    rcases hb with rfl | rfl
    · exact ((mul_le_of_le_one_left hu ht').trans hu').trans
        (by simpa using le_abs_self (k * u))
    have hu1 : u ≤ 1 := by linarith only [hu', h, ht]
    apply (mul_le_of_le_one_right ht hu1).trans
    exact (by linarith only [h] : t ≤ -(k * u - 1)).trans (neg_le_abs _)
  · simp [h]

variable {α Ω : Type*} [Fintype Ω] [DecidableEq σ] {A : DFA α σ} {R X : Finset σ}
    {d : FiniteLaw Ω} {W : Ω → List α} {ε τ E : ℝ} {k : ℕ}

theorem bad_mass (hr : R.Nonempty) (hk : 1 ≤ k) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hm : Mixer A d W ε)
    (he : ∑ x, |k * meanCounts A R d W x - setRow X x| ≤ E)
    (x : σ) :
    d.prob (fun i => k * meanCounts A R d W (A.evalFrom x (W i)) < 1 - τ / 2)
      ≤ ε + E / (τ / 2 * R.card) := by
  let m := meanCounts A R d W
  let B (y : σ) := k * m y < 1 - τ / 2
  let b := FiniteLaw.uniformOn R hr
  let q := A.wordLaw d W b
  have hp : d.prob (fun i => B (A.evalFrom x (W i))) = (outputLaw A d W x).prob B := by
    rw [outputLaw, FiniteLaw.prob, FiniteLaw.prob, FiniteLaw.mean_transport]
  apply (hp.trans_le (prob_compare _ q B)).trans
  refine add_le_add (hm.input x b) ?_
  have hr' : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hr)
  apply (le_div_iff₀' (by positivity : 0 < τ / 2 * R.card)).mpr
  apply le_trans _ he
  rw [FiniteLaw.prob, FiniteLaw.mean, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have hrow : (R.card : ℝ) * q.wt y = m y := (meanCounts_eq A hr d W y).symm
  rw [mul_assoc, ← mul_assoc (R.card : ℝ), hrow]
  apply low_mass (t := τ / 2) (k := (k : ℝ)) (by positivity) (by linarith only [hτ']) (by exact_mod_cast hk)
    (meanCounts_nonneg A R d W y)
  by_cases hy : y ∈ X <;> simp [setRow, hy]

end Cerny.Chart
