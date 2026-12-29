module

public import Cerny.PhaseRowanClip

/-!
# Rowan. Two adjacent games with small value increase
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan.ClipGame

open scoped Classical

universe u v

variable {ι : Type u} [Finite ι] {Λ : Type v} [Fintype Λ] {n a b B : ℕ}
    {G : ClipGame ι Λ n} {δ E : ℝ}

theorem Saddle.nonneg (z : G.Saddle δ a b) (hδ : 0 ≤ δ) :
    0 ≤ z.value := by
  apply le_trans _ (z.upper ⟨[], Nat.zero_le _⟩)
  exact z.last.le_mean fun _ => G.score_nonneg hδ _ _

theorem Saddle.bound (z : G.Saddle δ a b) (h : G.Bounded E B) (ha : a ≤ B) :
    z.value ≤ E := by
  apply le_trans (z.lower (⟨[], Nat.zero_le _⟩, fun _ => ∅))
  apply z.first.mean_le
  intro i
  simpa only [payoff, List.append_nil] using G.score_empty h ha i δ

theorem one_increment {J : ℕ} (hJ : 0 < J) {f : ℕ → ℝ}
    (ha : 0 ≤ f 0) (hb : f J ≤ E) :
    ∃ i : ℕ, i < J ∧ f (i+1) - f i ≤ E / J := by
  by_contra! h
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hJ.ne')
    (fun i hi => h i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub f, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hJ).ne'] at hsum
  linarith only [ha, hb, hsum]

/-- R1.2. Choose consecutive budgets differing by n letters.
The denominator is kept integral for the subsequent error calculation. -/
theorem small_step (G : ClipGame ι Λ n) (hn : 0 < n) (hB : n ≤ B)
    (hδ : 0 ≤ δ) (hE : G.Bounded E B) :
    ∃ a b a' b' : ℕ, a' + b' ≤ B ∧ a + n ≤ a' ∧ n + b' ≤ b ∧
      ∃ z : G.Saddle δ a b, ∃ w : G.Saddle δ a' b',
      w.value - z.value ≤ E / (↑(B / n) : ℝ) := by
  classical
  let J := B / n
  have hJ : 0 < J := Nat.div_pos hB hn
  let R (k : ℕ) := Classical.choice (G.saddle_exists δ (k*n) (B - k*n))
  have hlast := (R J).bound hE (Nat.div_mul_le_self B n)
  obtain ⟨i, hi, hv⟩ := one_increment (f := fun i => (R i).value)
    hJ ((R 0).nonneg hδ) hlast
  have hle : (i + 1) * n ≤ B :=
    (Nat.mul_le_mul_right n hi).trans (Nat.div_mul_le_self B n)
  refine ⟨i*n, B - i*n, (i+1)*n, B - (i+1)*n, ?_, ?_, ?_, R i, R (i+1), hv⟩
  · omega
  · rw [Nat.succ_mul]
  · rw [Nat.succ_mul] at hle ⊢
    omega

end Cerny.Rowan.ClipGame
