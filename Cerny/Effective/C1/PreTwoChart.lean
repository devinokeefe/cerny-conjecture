module

public import Cerny.Main
public import Cerny.Effective.C1.PreTwo

/-!
# The chart below the quadratic scale

At one size. On the pre-two window of `pretwo_window`, with `ξ = w/80`,
a price-`n^{-1+4ξ}` minimizer `a` is short (`|a| ≤ n^{2-20ξ}`), has a route of length
`2 n^{2-20ξ}` with loss `n^{1-6ξ}` (`Cerny.Rowan.cheap_draw`), loses little under returns of length
`n^{2-ξ}`, and is coarsely flat against the profile below `n^2` (`CoarseBelowTwo`).
-/

@[expose] public section

namespace Cerny.Effective.C1

open Cerny

universe u

variable {ι : Type u} {n : ℕ}

/-- Lemma 4.9 (i): the chart word is short. -/
theorem pretwo_short (A : DFA ι (Fin n)) {L₀ : ℕ} (hcomp : A.WordComparison L₀ (1 / 2))
    (hn : 2 ≤ n) {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1 / 40) {a : List ι}
    (ha : A.PriceMinimizer ((n : ℝ) ^ (1 - (2 - 4 * ξ))) a)
    (hL : (L₀ : ℝ) ≤ (n : ℝ) ^ (2 - 30 * ξ))
    (hco : 64 * (A.rankR (powerBudget n (2 - 30 * ξ)) - A.rankR (powerBudget n (2 - 2 * ξ))) ≤
      A.rankR (powerBudget n (2 - 2 * ξ)) / 2)
    (h40 : 40 ≤ (n : ℝ) ^ (2 * ξ))
    (h9 : 9 * (Real.log n / Real.log 2) ≤ (n : ℝ) ^ (10 * ξ)) :
    a.length ≤ powerBudget n (2 - 20 * ξ) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hb := Rowan.price_length (Q := 2 - 4 * ξ) (a := 2 - 30 * ξ) (d := 2 - 2 * ξ) ha hcomp hL hn2
    (by linarith) (by linarith) (by linarith)
    (by rw [show 2 - 2 * ξ - (2 - 4 * ξ) = 2 * ξ by ring]; exact h40) hco
  apply Nat.le_floor
  refine hb.trans ?_
  have e : (n : ℝ) ^ (2 - 20 * ξ) = (n : ℝ) ^ (10 * ξ) * (n : ℝ) ^ (2 - 30 * ξ) := by
    rw [← Real.rpow_add hn0]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right h9 (by positivity)

/-- Lemma 4.9: the density of the chart word lies between `r(n^{2-2ξ})/n` and
`r(n^{2-30ξ})/n + n^{-26ξ}`. -/
theorem pretwo_rank (A : DFA ι (Fin n)) (hn : 2 ≤ n) {ξ : ℝ} (hξ1 : ξ ≤ 1 / 40) {a : List ι}
    (ha : A.PriceMinimizer ((n : ℝ) ^ (1 - (2 - 4 * ξ))) a) (h40 : 40 ≤ (n : ℝ) ^ (2 * ξ)) :
    A.rankR (powerBudget n (2 - 2 * ξ)) ≤ A.rank a ∧
      (A.rank a : ℝ) ≤ A.rankR (powerBudget n (2 - 30 * ξ)) + (n : ℝ) ^ (1 - 26 * ξ) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨h1, h2⟩ := DFA.PriceMinimizer.interior_rank (a := 2 - 30 * ξ) (Q := 2 - 4 * ξ) (d := 2 - 2 * ξ) ha hn2
    (by linarith) (by rw [show 2 - 2 * ξ - (2 - 4 * ξ) = 2 * ξ by ring]; exact h40)
  refine ⟨(div_le_div_iff_of_pos_right hn0).mp h1, ?_⟩
  have e : 1 / (n : ℝ) ^ (2 - 4 * ξ - (2 - 30 * ξ)) = (n : ℝ) ^ (1 - 26 * ξ) / n := by
    rw [show 2 - 4 * ξ - (2 - 30 * ξ) = 26 * ξ by ring, one_div, ← Real.rpow_neg hn0.le,
      sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
    field_simp
  rw [e, ← add_div, div_le_div_iff_of_pos_right hn0] at h2
  exact h2

/-- Lemma 4.9 (iii): returns of length `n^{2-ξ}` lose at most `r(n^{2-30ξ}) - r(n^{2-ξ/2})`
plus `n^{1-26ξ}`. -/
theorem pretwo_returns (A : DFA ι (Fin n)) (hn : 2 ≤ n) {ξ : ℝ} (hξ : 0 < ξ) {a : List ι}
    (hshort : a.length ≤ powerBudget n (2 - 20 * ξ))
    (hup : (A.rank a : ℝ) ≤ A.rankR (powerBudget n (2 - 30 * ξ)) + (n : ℝ) ^ (1 - 26 * ξ))
    (h3 : 3 ≤ (n : ℝ) ^ (ξ / 2)) (v : List ι) (hv : v.length ≤ powerBudget n (2 - ξ)) :
    ((A.rank a - (A.act (A.fullImage a) (v ++ a)).card : ℕ) : ℝ) ≤
      (A.rankR (powerBudget n (2 - 30 * ξ)) - A.rankR (powerBudget n (2 - ξ / 2))) +
        (n : ℝ) ^ (1 - 26 * ξ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hcard : (A.act (A.fullImage a) (v ++ a)).card = A.rank (a ++ (v ++ a)) := by
    rw [DFA.rank, DFA.fullImage_append]
  have hle : (A.act (A.fullImage a) (v ++ a)).card ≤ A.rank a := by
    rw [hcard]; exact A.rank_append_le_left _ _
  rw [Nat.cast_sub hle, hcard]
  -- the length of `a v a`
  have hlen : (a ++ (v ++ a)).length ≤ powerBudget n (2 - ξ / 2) := by
    apply Nat.le_floor
    simp only [List.length_append]
    push_cast
    have ha : (a.length : ℝ) ≤ (n : ℝ) ^ (2 - ξ) := by
      have : (a.length : ℝ) ≤ (n : ℝ) ^ (2 - 20 * ξ) :=
        (Nat.cast_le.mpr hshort).trans (powerBudget_le _)
      exact this.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    have hv' : (v.length : ℝ) ≤ (n : ℝ) ^ (2 - ξ) :=
      (Nat.cast_le.mpr hv).trans (powerBudget_le _)
    have e : (n : ℝ) ^ (2 - ξ / 2) = (n : ℝ) ^ (ξ / 2) * (n : ℝ) ^ (2 - ξ) := by
      rw [← Real.rpow_add hn0]; ring_nf
    rw [e]
    have : 0 ≤ (n : ℝ) ^ (2 - ξ) := by positivity
    nlinarith
  have hr : A.rankR (powerBudget n (2 - ξ / 2)) ≤ A.rank (a ++ (v ++ a)) := by
    unfold DFA.rankR; exact_mod_cast A.minRank_le hlen
  linarith

end Cerny.Effective.C1

namespace Cerny.Effective.C1

open Cerny

universe u

variable {ι : Type u} {n : ℕ}

/-- The fine error below `n^2` in density. -/
theorem fine_err {κ ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hκ1 : κ ≤ 1)
    (hp : 2 / ε ≤ (n : ℝ) ^ κ) : (1 + (n : ℝ) ^ (1 - κ) / 6) / n ≤ ε :=
  tol_of_pow hκ1 hε hn hp

/-- `n^{1-e}/n ≤ ε` once `n^κ ≥ 1/ε` and `κ ≤ e`. -/
theorem pow_err {κ e ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) (hκe : κ ≤ e)
    (hp : 1 / ε ≤ (n : ℝ) ^ κ) : (n : ℝ) ^ (1 - e) / n ≤ ε := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have e1 : (n : ℝ) ^ (1 - e) / n = 1 / (n : ℝ) ^ e := by
    rw [Real.rpow_sub hn0, Real.rpow_one]; field_simp
  rw [e1, div_le_iff₀ (by positivity)]
  have : (n : ℝ) ^ κ ≤ (n : ℝ) ^ e := Real.rpow_le_rpow_of_exponent_le hn1 hκe
  have h2 : 1 ≤ ε * (n : ℝ) ^ κ := by rwa [div_le_iff₀' hε] at hp
  nlinarith

/-- Lemma 4.9: the density of the chart word is within `tol` of the window value. -/
theorem fc_density (A : DFA ι (Fin n)) {ξ E P tol : ℝ} {a : List ι} (hn0 : (0 : ℝ) < n)
    (htol : 0 ≤ tol)
    (hlo : A.rankR (powerBudget n (2 - 2 * ξ)) ≤ A.rank a)
    (hup : (A.rank a : ℝ) ≤ A.rankR (powerBudget n (2 - 30 * ξ)) + P)
    (hmono : A.rankR (powerBudget n (2 - 30 * ξ)) ≤ A.rankR (powerBudget n (2 - 40 * ξ)))
    (hfine : A.rankR (powerBudget n (2 - 40 * ξ)) - A.rankR (powerBudget n (2 - 2 * ξ)) ≤ E)
    (hE : E / n ≤ tol / 2) (hP : P / n ≤ tol / 4) :
    |(A.rank a : ℝ) / n - A.rankR (powerBudget n (2 - 40 * ξ)) / n| ≤ tol := by
  rw [abs_le]
  constructor
  · have h1 : (A.rankR (powerBudget n (2 - 40 * ξ)) - A.rankR (powerBudget n (2 - 2 * ξ))) / n ≤
        tol / 2 := (div_le_div_of_nonneg_right hfine hn0.le).trans hE
    rw [sub_div] at h1
    have h2 : A.rankR (powerBudget n (2 - 2 * ξ)) / n ≤ A.rank a / n :=
      div_le_div_of_nonneg_right hlo hn0.le
    linarith
  · have h1 : (A.rank a : ℝ) / n ≤ A.rankR (powerBudget n (2 - 30 * ξ)) / n + P / n := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hup hn0.le
    have h2 : A.rankR (powerBudget n (2 - 30 * ξ)) / n ≤ A.rankR (powerBudget n (2 - 40 * ξ)) / n :=
      div_le_div_of_nonneg_right hmono hn0.le
    linarith

/-- Lemma 4.9: the route deficit. -/
theorem fc_deficit (A : DFA ι (Fin n)) {ξ ζ : ℝ} {a : List ι} (hn1 : (1 : ℝ) ≤ n) (hζ : 0 < ζ)
    (hrank : ζ * n ≤ A.rank a) (h5 : 1 / ζ ≤ (n : ℝ) ^ (5 * ξ)) :
    (powerBudget n (1 - 6 * ξ) : ℝ) * (n : ℝ) ^ ξ ≤ A.rank a := by
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (powerBudget n (1 - 6 * ξ) : ℝ) ≤ (n : ℝ) ^ (1 - 6 * ξ) := powerBudget_le _
  have h2 : (n : ℝ) ^ (1 - 6 * ξ) * (n : ℝ) ^ ξ = n / (n : ℝ) ^ (5 * ξ) := by
    rw [← Real.rpow_add hn0, show 1 - 6 * ξ + ξ = 1 - 5 * ξ by ring, Real.rpow_sub hn0,
      Real.rpow_one]
  have h3 : n / (n : ℝ) ^ (5 * ξ) ≤ ζ * n := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ ζ * (n : ℝ) ^ (5 * ξ) := by rwa [div_le_iff₀' hζ] at h5
    nlinarith
  calc (powerBudget n (1 - 6 * ξ) : ℝ) * (n : ℝ) ^ ξ ≤ (n : ℝ) ^ (1 - 6 * ξ) * (n : ℝ) ^ ξ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ A.rank a := by rw [h2]; linarith

/-- Lemma 4.9 (iii) in density form. -/
theorem fc_returns (A : DFA ι (Fin n)) (hn : 2 ≤ n) {ξ E P τ : ℝ} (hξ : 0 < ξ) (hτ : 0 ≤ τ)
    {a : List ι}
    (hshort : a.length ≤ powerBudget n (2 - 20 * ξ))
    (hup : (A.rank a : ℝ) ≤ A.rankR (powerBudget n (2 - 30 * ξ)) + (n : ℝ) ^ (1 - 26 * ξ))
    (h3 : 3 ≤ (n : ℝ) ^ (ξ / 2))
    (hfine : A.rankR (powerBudget n (2 - 30 * ξ)) - A.rankR (powerBudget n (2 - ξ / 2)) ≤ E)
    (hP : P = (n : ℝ) ^ (1 - 26 * ξ)) (hE : E / n ≤ τ / 2) (hP' : P / n ≤ τ / 4)
    (v : List ι) (hv : v.length ≤ powerBudget n (2 - ξ)) :
    (((A.rank a - (A.act (A.fullImage a) (v ++ a)).card : ℕ) : ℝ) ≤ τ * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr := pretwo_returns A hn hξ hshort hup h3 v hv
  rw [← hP] at hr
  have : (E + P) / n ≤ τ := by rw [add_div]; linarith
  rw [div_le_iff₀ hn0] at this
  linarith

/-- The flat window below `n^2` in density. -/
theorem fc_flat (A : DFA ι (Fin n)) {ξ E tol h : ℝ} (hn1 : (1 : ℝ) ≤ n) (hh : 2 - 40 * ξ ≤ h)
    (hfine : A.rankR (powerBudget n (2 - 40 * ξ)) - A.rankR (powerBudget n h) ≤ E)
    (hE : E / n ≤ tol / 2) :
    |A.rankR (powerBudget n h) / n - A.rankR (powerBudget n (2 - 40 * ξ)) / n| ≤ tol := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hmono : A.rankR (powerBudget n h) ≤ A.rankR (powerBudget n (2 - 40 * ξ)) :=
    A.rankR_antitone (powerBudget_mono hn1 hh)
  rw [abs_sub_comm, abs_of_nonneg (by rw [← sub_div]; exact div_nonneg (by linarith) hn0.le),
    ← sub_div]
  have h1 := (div_le_div_of_nonneg_right hfine hn0.le).trans hE
  have : 0 ≤ tol := by
    have : 0 ≤ (A.rankR (powerBudget n (2 - 40 * ξ)) - A.rankR (powerBudget n h)) / n :=
      div_nonneg (by linarith) hn0.le
    linarith
  linarith

/-- Lemma 4.9 (iv): coarse flatness against the chart word. -/
theorem fc_coarse (A : DFA ι (Fin n)) {ξ E P ζ u : ℝ} {a : List ι} (hn0 : (0 : ℝ) < n)
    (hζ : 0 < ζ) (hrank : ζ * n ≤ A.rank a)
    (hup : (A.rank a : ℝ) ≤ A.rankR (powerBudget n (2 - 30 * ξ)) + P)
    (hfine : A.rankR (powerBudget n (2 - 30 * ξ)) - A.rankR (powerBudget n (2 - u)) ≤ E)
    (hE : E / n ≤ ζ / 200) (hP : P / n ≤ ζ / 400) (hn400 : 400 / ζ ≤ n) :
    10 * ((A.rank a : ℝ) - A.rankR (powerBudget n (2 - u)) + 1) ≤ A.rank a ∧
      99 / 100 * (A.rank a : ℝ) ≤ A.rankR (powerBudget n (2 - u)) := by
  have h2 : (1 : ℝ) / n ≤ ζ / 400 := by
    have h400 : 400 ≤ ζ * n := by rwa [div_le_iff₀' hζ] at hn400
    rw [div_le_iff₀ hn0]; nlinarith
  have hEP : (E + P) / n ≤ ζ / 100 := by rw [add_div]; linarith
  have hsum : (E + P + 1) / n ≤ ζ / 100 := by rw [add_div, add_div]; linarith
  rw [div_le_iff₀ hn0] at hEP hsum
  constructor
  · nlinarith
  · nlinarith

end Cerny.Effective.C1
