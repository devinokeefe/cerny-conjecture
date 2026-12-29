module

public import Cerny.FanMargin

/-!
# Case B, Part 5.6. Selecting a short additive plateau

A finite telescoping argument gives one interval of the required
width. The chosen numerical parameters are polynomial in the packet
size bound for fixed reciprocal density.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

/-- B5.6.11. Choose one small additive drop without requiring strict
decrease or an optimizer in the time parameter. -/
theorem small_drop (f : ℕ → ℝ) (W E : ℕ) (he : 0 < E) (N : ℝ)
    (h₀ : f 0 ≤ N) (hn : 0 ≤ f (E * W)) :
    ∃ i < E, (E : ℝ) * (f (i * W) - f (i * W + W)) ≤ N := by
  by_contra! h
  have aux (j : ℕ) (hj : j ≤ E) :
      (j : ℝ) * N < E * (f 0 - f (j * W)) ∨ j = 0 := by
    induction j with
    | zero => exact .inr rfl
    | succ j ih =>
      have ht := h j hj
      left
      rw [Nat.succ_mul, Nat.cast_succ]
      rcases ih (by omega) with h' | rfl
      · linarith
      · rw [Nat.zero_mul] at ht ⊢
        push_cast
        linarith
  have h' := (aux E le_rfl).resolve_right he.ne'
  exact h'.not_ge (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

variable {n d k r D E : ℕ} {p q : ℝ}

/-- B5.6.12. Convert the plateau drop and the lower bound from R
to all four quantitative covering margins. -/
theorem CoverMargin.of_drop (hn : 0 < n) (hr : 0 < r) (hk : 4 * r ≤ k)
    (hD : 4 * r * (d + 1) ^ (k + 1) ≤ D)
    (hE : 4 * r * (1 + 2 * d) ^ (2 * k) * d * D ≤ E)
    (hq : (n : ℝ) ≤ r * q) (hp : q ≤ p)
    (hl : (E : ℝ) * (p - q) ≤ n) :
    CoverMargin n d k p q (1 / D) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hq' : 0 < q := pos_of_mul_pos_right ((Nat.cast_pos.mpr hn).trans_le hq) hr'.le
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hd' : (0 : ℝ) < D := Nat.cast_pos.mpr hd
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hk₁ : (4 : ℝ) * r ≤ k := by exact_mod_cast hk
  refine ⟨hq', hk', by positivity, (div_le_one hd').mpr h1, hp, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hk₁ hq'.le]
  · have hD' : 4 * (r : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (k + 1) ≤ D := by exact_mod_cast hD
    rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ hd']
    have h₁ := mul_le_mul_of_nonneg_right hD' hq'.le
    have h₂ := mul_le_mul_of_nonneg_right hq
      (by positivity : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ (k + 1))
    linarith
  · have hE' : 4 * (r : ℝ) * (1 + 2 * (d : ℝ)) ^ (2*k) * d * D ≤ E := by exact_mod_cast hE
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd']
    apply le_of_mul_le_mul_left _ hr'
    linarith [mul_le_mul_of_nonneg_right hE' (sub_nonneg.mpr hp)]

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] {A : DFA α σ}
    {R : Finset σ} {u H : ℕ}

theorem density_capacity (hp : A.Protected R H) (hdense : Fintype.card σ ≤ R.card * r) :
    (Fintype.card σ : ℝ) ≤ r * capacity A H := by
  have h₀ : (Fintype.card σ : ℝ) ≤ (R.card : ℝ) * r := by exact_mod_cast hdense
  rw [mul_comm] at h₀
  exact h₀.trans (mul_le_mul_of_nonneg_left
    ((optimum A H Finset.univ).lower hp (Finset.subset_univ R)) (Nat.cast_nonneg _))

/-- B5.6.13. A good covering interval at finite parameters. -/
theorem exists_margin (hp : A.Protected R H) (hdense : Fintype.card σ ≤ R.card * r)
    (hr : 0 < r) (hk : 4 * r ≤ k) (he : 0 < E)
    (hD : 4 * r * (d + 1) ^ (k + 1) ≤ D)
    (hE : 4 * r * (1 + 2 * d) ^ (2 * k) * d * D ≤ E)
    (hH : E * (u + 2 * k * u) ≤ H) :
    ∃ L, L + u + 2 * k * u ≤ H ∧
      CoverMargin (Fintype.card σ) d k (capacity A L)
        (capacity A (L + u + 2 * k * u)) (1 / D) := by
  let W := u + 2 * k * u
  obtain ⟨i, hi, hdrop⟩ :=
    small_drop (capacity A) W E he (Fintype.card σ) (Packing.bound _) (Packing.nonneg _)
  have hL : i * W + W ≤ H := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right W hi).trans hH
  refine ⟨i * W, ?_, ?_⟩
  · rw [Nat.add_assoc]
    exact hL
  · rw [Nat.add_assoc]
    exact CoverMargin.of_drop A.card_pos hr hk hD hE
      (density_capacity (hp.mono hL) hdense)
      (capacity_antitone A (Nat.le_add_right _ _)) hdrop

end Cerny.Fan
