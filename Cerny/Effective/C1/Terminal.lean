module

public import Cerny.Main

/-!
# The terminal price at one size

With the price raised to `P = 8/ζ + 1/tol`, a price-`P/n^2` minimizer has
length at most `min(tol, ζ/8) n^3`, density at least `ζ`, and rank at most
`r(n^q) + P n^{q-2}` for every exponent `q`.
-/

@[expose] public section

namespace Cerny.Effective.C1

open Cerny

universe u

variable {ι : Type u} {n : ℕ}

/-- A minimizer at price `p` has rank at most `r(t) + p t` for every budget `t`. -/
theorem minimizer_rank_le {A : DFA ι (Fin n)} {p : ℝ} {w : List ι} (hw : A.PriceMinimizer p w)
    (hp : 0 ≤ p) (t : ℕ) : (A.rank w : ℝ) ≤ A.rankR t + p * t := by
  obtain ⟨v, hv, hrv⟩ := A.exists_minRank t
  have h := hw v
  have hv' : (v.length : ℝ) ≤ t := by exact_mod_cast hv
  have : (A.rank v : ℝ) = A.rankR t := by unfold DFA.rankR; rw [hrv]
  have hw0 : 0 ≤ p * (w.length : ℝ) := by positivity
  nlinarith

/-- The terminal word. -/
theorem terminal_word (A : DFA ι (Fin n)) (hs : A.Synchronizing) {ζ tol : ℝ} (hζ : 0 < ζ)
    (hζ1 : ζ ≤ 1) (htol : 0 < tol) (htolζ : tol ≤ ζ)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold) (hn : 1 ≤ n) :
    ∃ (P : ℝ) (w : List ι), 1 ≤ P ∧ P ≤ 9 / (ζ * tol) ∧ A.PriceMinimizer (P / (n : ℝ) ^ 2) w ∧
      (w.length : ℝ) ≤ tol * (n : ℝ) ^ 3 ∧ ζ ≤ (A.rank w : ℝ) / n ∧
      ∀ t : ℕ, (A.rank w : ℝ) / n ≤ A.rankR t / n + P * t / (n : ℝ) ^ 3 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have htol1 : tol ≤ 1 := htolζ.trans hζ1
  set P := 8 / ζ + 1 / tol with hP
  have hP1 : 1 / tol ≤ P := by
    have : 0 ≤ 8 / ζ := by positivity
    linarith
  have hP8 : 8 / ζ ≤ P := by
    have : 0 ≤ 1 / tol := by positivity
    linarith
  have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hP1
  have hp : 0 ≤ P / (n : ℝ) ^ 2 := by positivity
  obtain ⟨w, hw⟩ := A.exists_priceMinimizer hp
  have hlen : P * w.length ≤ (n : ℝ) ^ 3 := by
    have h := hw.price_le_card
    rw [Fintype.card_fin] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
    nlinarith
  have hlen' : (w.length : ℝ) ≤ (n : ℝ) ^ 3 / P := by
    rw [le_div_iff₀ hPpos]; linarith
  refine ⟨P, w, ?_, ?_, hw, ?_, ?_, ?_⟩
  · have : 1 ≤ 1 / tol := by rw [le_div_iff₀ htol]; linarith
    linarith
  · have h1 : 8 / ζ ≤ 8 / (ζ * tol) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have h2 : 1 / tol ≤ 1 / (ζ * tol) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have : 9 / (ζ * tol) = 8 / (ζ * tol) + 1 / (ζ * tol) := by ring
    linarith
  · refine hlen'.trans ?_
    rw [div_le_iff₀ hPpos]
    have : 1 ≤ tol * P := by rwa [div_le_iff₀' htol] at hP1
    have h3 : (n : ℝ) ^ 3 * 1 ≤ (n : ℝ) ^ 3 * (tol * P) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  · -- `2 |w| ≤ ζ n^3`, then the rank floor
    have h2 : 2 * (w.length : ℝ) ≤ ζ * (n : ℝ) ^ 3 := by
      have : (n : ℝ) ^ 3 / P ≤ ζ * (n : ℝ) ^ 3 / 8 := by
        rw [div_le_div_iff₀ hPpos (by norm_num)]
        have : 8 ≤ ζ * P := by rwa [div_le_iff₀' hζ] at hP8
        have h3 : (n : ℝ) ^ 3 * 8 ≤ (n : ℝ) ^ 3 * (ζ * P) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        linarith
      linarith
    have hfl := A.rankR_ge_of_budget hs ht (H := w.length) h2
    have hle : A.rankR w.length ≤ A.rank w := by
      unfold DFA.rankR; exact_mod_cast A.minRank_le le_rfl
    rw [le_div_iff₀ hn0]
    linarith
  · intro t
    have h := minimizer_rank_le hw hp t
    have h2 := div_le_div_of_nonneg_right h hn0.le
    have e : (A.rankR t + P / (n : ℝ) ^ 2 * t) / n = A.rankR t / n + P * t / (n : ℝ) ^ 3 := by
      field_simp
    linarith

end Cerny.Effective.C1
