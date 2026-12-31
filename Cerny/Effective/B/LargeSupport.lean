module

public import Cerny.Effective.B.SmallSupport

/-!
# Large support at one size (core of `large_support_at`)

The single-size form of `Cerny.Rowan.First.large_support`. The inputs are the data of a
chart below `n^2` (a route with its four bounds and the returns of the chart word `a`), a
terminal price-`p` minimizer `w` with `n^{-2} ≤ p ≤ n^{-2+ξ/2}` and `p|w| ≤ τn`, and a
selector `D` universal at a cutoff `Kt ≥ 4/ζ`.

* `rank w ≥ ζn` by the rank floor, since `|w| ≤ τn³`.
* The integer `k` is the nearest integer to `b = |Qa|/|Qw|`: `Route.ratio_gap` bounds
  `dist(b, ℤ)·|Qw|` by `2d + 2(b p(|w|+B) + |Qa|ρ) ≤ ζn/10`, and `1/2 ≤ b ≤ 1/ζ`.
* Then `small_support_16` applies with `β = ζ` and `k ≤ 2/ζ`.
-/

@[expose] public section

namespace Cerny.Effective.B

open Cerny Cerny.Rowan

universe u

/-- The terminal word of a slow automaton has rank at least `ζn`. -/
theorem terminal_rank {ι : Type u} {n : ℕ} {A : DFA ι (Fin n)} (hs : A.Synchronizing)
    {ζ τ p : ℝ} (hτζ : τ ≤ ζ / 2) (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold)
    (hn : 0 < (n : ℝ)) {w : List ι} (hp1 : 1 / (n : ℝ) ^ 2 ≤ p)
    (hshort : p * w.length ≤ τ * n) : ζ * n ≤ A.rank w := by
  have h1 := A.resetThreshold_minRank_real hs w.length
  have h2 : (A.minRank w.length : ℝ) ≤ A.rank w := by exact_mod_cast A.minRank_le le_rfl
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  have hlen : (w.length : ℝ) ≤ τ * (n : ℝ) ^ 3 := by
    have h3 : (w.length : ℝ) / (n : ℝ) ^ 2 ≤ τ * n := by
      have := mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg (α := ℝ) w.length)
      rw [one_div_mul_eq_div] at this
      linarith
    rw [div_le_iff₀ hn2] at h3
    nlinarith
  have h5 : 2 * (ζ * (n : ℝ) ^ 3) ≤ 2 * (τ * (n : ℝ) ^ 3) + (A.rank w : ℝ) * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2 hn2.le
    linarith
  have h6 : ζ * n * (n : ℝ) ^ 2 ≤ (A.rank w : ℝ) * (n : ℝ) ^ 2 := by
    have : ζ * n * (n : ℝ) ^ 2 = ζ * (n : ℝ) ^ 3 := by ring
    have h7 : 2 * (τ * (n : ℝ) ^ 3) ≤ ζ * (n : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hτζ (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
      linarith
    linarith
  exact le_of_mul_le_mul_right h6 hn2

/-- The integer ratio `k` of the chart and the terminal word, by `Route.ratio_gap`. -/
theorem terminal_ratio {ι : Type u} {n : ℕ} {A : DFA ι (Fin n)} {a w : List ι}
    {G : Stat.Draw ι} {B d : ℕ} {ζ ξ τ ρ p : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (g : Route A (A.fullImage a) G B d ρ) (hB : (B : ℝ) ≤ (n : ℝ) ^ (2 - 10 * ξ))
    (hd : (d : ℝ) * (n : ℝ) ^ ξ ≤ A.rank a) (hρ : ρ * (n : ℝ) ^ 4 ≤ 1)
    (ha : a.length ≤ powerBudget n (2 - 20 * ξ)) (hξ : 0 < ξ)
    (hw : A.PriceMinimizer p w) (hp0 : 0 ≤ p) (hdisp : p * (n : ℝ) ^ (2 - ξ / 2) ≤ 1)
    (hshort : p * w.length ≤ τ * n) (hrank : ζ * n ≤ A.rank w)
    (hn1 : 1 ≤ (n : ℝ)) (hnξ : 80 / ζ ≤ (n : ℝ) ^ ξ) (hτ : τ ≤ ζ ^ 2 / 80)
    (hn : 160 / ζ ^ 2 ≤ (n : ℝ)) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 2 / ζ ∧
      |((A.fullImage a).card : ℝ) / A.rank w - k| ≤ 1 / 10 := by
  have hn0 : 0 < (n : ℝ) := by linarith
  set Y := A.fullImage a with hYdef
  have hYa : (Y.card : ℝ) = A.rank a := rfl
  have hY : (Y.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ Y).trans_eq (Fintype.card_fin n)
  have hζn : 0 < ζ * n := by positivity
  have hrw : 0 < (A.rank w : ℝ) := lt_of_lt_of_le hζn hrank
  -- ζ n is large
  have hF5 : 1 / ζ ≤ ζ * n / 160 := by
    rw [div_le_iff₀ hζ]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < ζ ^ 2)).mp hn
    nlinarith
  have hF6 : 1 ≤ 1 / ζ := by rw [le_div_iff₀ hζ]; linarith
  set b := (Y.card : ℝ) / A.rank w with hbdef
  -- bounds on b
  have hb_le : b ≤ 1 / ζ := by
    rw [hbdef, div_le_iff₀ hrw]
    have : (1 : ℝ) / ζ * (ζ * n) = n := by field_simp
    nlinarith
  have hpa : p * a.length ≤ 1 := by
    have h1 : (a.length : ℝ) ≤ (n : ℝ) ^ (2 - 20 * ξ) :=
      (Nat.cast_le.mpr ha).trans (Nat.floor_le (by positivity))
    have h2 : (n : ℝ) ^ (2 - 20 * ξ) ≤ (n : ℝ) ^ (2 - ξ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc p * a.length ≤ p * (n : ℝ) ^ (2 - ξ / 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hp0
      _ ≤ 1 := hdisp
  have hrw_a : (A.rank w : ℝ) ≤ A.rank a + 1 := by
    have := hw a
    nlinarith [mul_nonneg hp0 (Nat.cast_nonneg (α := ℝ) w.length)]
  have hb_ge : 1 / 2 ≤ b := by
    rw [hbdef, le_div_iff₀ hrw, hYa]
    linarith
  -- the gap
  set δ := |b - (round b : ℝ)| with hδdef
  have hgap : ∀ k : ℕ, δ ≤ |(k : ℝ) - b| := by
    intro k
    rw [abs_sub_comm]
    have := round_le b (k : ℤ)
    simpa using this
  have hg := g.ratio_gap hbdef hp0 hw hgap
  simp only [sub_self, abs_zero, mul_zero, add_zero] at hg
  -- the right side is at most ζ n / 10
  have hF1 : (d : ℝ) ≤ ζ * n / 80 := by
    have h1 : (d : ℝ) * (80 / ζ) ≤ n := by
      calc (d : ℝ) * (80 / ζ) ≤ d * (n : ℝ) ^ ξ :=
            mul_le_mul_of_nonneg_left hnξ (Nat.cast_nonneg _)
        _ ≤ A.rank a := hd
        _ ≤ n := by rw [← hYa]; exact hY
    have e : (d : ℝ) * (80 / ζ) = d * 80 / ζ := by ring
    rw [e, div_le_iff₀ hζ] at h1
    linarith
  have hpB : p * B ≤ 1 := by
    have h2 : (n : ℝ) ^ (2 - 10 * ξ) ≤ (n : ℝ) ^ (2 - ξ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc p * B ≤ p * (n : ℝ) ^ (2 - ξ / 2) := mul_le_mul_of_nonneg_left (hB.trans h2) hp0
      _ ≤ 1 := hdisp
  have hF3 : (Y.card : ℝ) * ρ ≤ 1 := by
    have hρ0 : 0 ≤ ρ := g.nonneg
    have h4 : (n : ℝ) ≤ (n : ℝ) ^ 4 := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
    calc (Y.card : ℝ) * ρ ≤ (n : ℝ) ^ 4 * ρ := mul_le_mul_of_nonneg_right (hY.trans h4) hρ0
      _ = ρ * (n : ℝ) ^ 4 := by ring
      _ ≤ 1 := hρ
  have hb0 : 0 ≤ b := by linarith
  have hF2 : b * p * (w.length + (B : ℝ)) ≤ 1 / ζ * (τ * n) + 1 / ζ := by
    have h1 : p * (w.length + (B : ℝ)) ≤ τ * n + 1 := by nlinarith
    have h2 : 0 ≤ p * (w.length + (B : ℝ)) := by positivity
    calc b * p * (w.length + (B : ℝ)) = b * (p * (w.length + (B : ℝ))) := by ring
      _ ≤ 1 / ζ * (τ * n + 1) := mul_le_mul hb_le h1 h2 (by positivity)
      _ = 1 / ζ * (τ * n) + 1 / ζ := by ring
  have hF4 : 1 / ζ * (τ * n) ≤ ζ * n / 80 := by
    have : τ / ζ ≤ ζ / 80 := by
      rw [div_le_iff₀ hζ]; nlinarith
    calc 1 / ζ * (τ * n) = τ / ζ * n := by ring
      _ ≤ ζ / 80 * n := mul_le_mul_of_nonneg_right this hn0.le
      _ = ζ * n / 80 := by ring
  have hδ : δ * A.rank w ≤ A.rank w / 10 := by
    have : δ * A.rank w ≤ ζ * n / 10 := by linarith
    linarith
  have hδ' : δ ≤ 1 / 10 :=
    le_of_mul_le_mul_right (show δ * A.rank w ≤ 1 / 10 * A.rank w by linarith) hrw
  -- the nearest integer
  have hr1 : (1 : ℤ) ≤ round b := by
    rw [round_eq, Int.le_floor]
    push_cast
    linarith
  refine ⟨(round b).toNat, ?_, ?_, ?_⟩
  · omega
  · have e : (((round b).toNat : ℕ) : ℝ) = (round b : ℝ) := by
      have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ round b by omega)
      exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h
    rw [e]
    have := round_le_add_half b
    have h2 : 1 / ζ + 1 / 2 ≤ 2 / ζ := by
      have : 1 / 2 ≤ 1 / ζ := by linarith
      have e2 : 2 / ζ = 1 / ζ + 1 / ζ := by ring
      linarith
    have : (round b : ℝ) ≤ b + 1 / 2 := by exact_mod_cast this
    linarith
  · have e : (((round b).toNat : ℕ) : ℝ) = (round b : ℝ) := by
      have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ round b by omega)
      exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h
    rw [e]
    exact hδ'

/-- The tolerance and threshold of `small_support_16` at an integer ratio `k ≤ 2/ζ`. -/
theorem large_numeric_k {n : ℕ} {ζ ξ τ : ℝ} (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) (hξ : 0 < ξ)
    (hξ4 : ξ ≤ 1 / 4) (hτle : τ ≤ Real.exp (-((((64 : ℕ) : ℝ) / (ζ * ξ)) ^ 64)))
    (hn : big 64 (ζ * ξ) ≤ n) :
    ∀ k : ℕ, (k : ℝ) ≤ 2 / ζ →
      τ ≤ Real.exp (-((((16 : ℕ) : ℝ) * k / (ζ * ξ)) ^ 16)) ∧
      big 16 (ζ * ξ / ((16 : ℕ) * k)) ≤ n := by
  have hzx : 0 < ζ * ξ := mul_pos hζ hξ
  have hzx1 : ζ * ξ ≤ 1 / 16 := by nlinarith
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = 1 / (ζ * ξ) := ⟨_, rfl⟩
  have hy16 : 16 ≤ y := by rw [hydef, le_div_iff₀ hzx]; linarith
  have hζy : 1 / ζ ≤ y := by
    rw [hydef]; exact div_le_div_of_nonneg_left (by norm_num) hzx (by nlinarith)
  have e64 : ((64 : ℕ) : ℝ) / (ζ * ξ) = 64 * y := by rw [hydef]; push_cast; ring
  intro k hk
  have hk' : ((16 : ℕ) : ℝ) * k / (ζ * ξ) ≤ 32 * y ^ 2 := by
    have e : ((16 : ℕ) : ℝ) * k / (ζ * ξ) = 16 * k * y := by rw [hydef]; push_cast; ring
    rw [e]
    have h1 : (k : ℝ) ≤ 2 * y := by
      have : 2 / ζ = 2 * (1 / ζ) := by ring
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hk0 : 0 ≤ ((16 : ℕ) : ℝ) * k / (ζ * ξ) := by positivity
  have hpow : (32 * y ^ 2) ^ 16 ≤ (64 * y) ^ 64 := by
    have h1 : (32 * y ^ 2) ^ 16 = 32 ^ 16 * y ^ 32 := by rw [mul_pow, ← pow_mul]
    have h2 : (64 * y) ^ 64 = 64 ^ 64 * y ^ 64 := mul_pow _ _ _
    have h3 : y ^ 32 ≤ y ^ 64 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [h1, h2]
    have : (32 : ℝ) ^ 16 ≤ 64 ^ 64 := by norm_num
    exact mul_le_mul this h3 (by positivity) (by positivity)
  constructor
  · refine hτle.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    rw [e64]
    calc (((16 : ℕ) : ℝ) * k / (ζ * ξ)) ^ 16 ≤ (32 * y ^ 2) ^ 16 :=
          pow_le_pow_left₀ hk0 hk' 16
      _ ≤ (64 * y) ^ 64 := hpow
  · refine le_trans ?_ hn
    unfold big
    apply Real.exp_le_exp.mpr
    rw [e64]
    by_cases hk0' : k = 0
    · subst hk0'
      simp
      positivity
    have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0'
    have e : ((16 : ℕ) : ℝ) / (ζ * ξ / ((16 : ℕ) * k)) = 256 * k * y := by
      rw [hydef]; push_cast; field_simp; ring
    rw [e]
    have h1 : 256 * (k : ℝ) * y ≤ 512 * y ^ 2 := by
      have : (k : ℝ) ≤ 2 * y := by
        have : 2 / ζ = 2 * (1 / ζ) := by ring
        linarith
      nlinarith
    calc (256 * (k : ℝ) * y) ^ 16 ≤ (512 * y ^ 2) ^ 16 :=
          pow_le_pow_left₀ (by positivity) h1 16
      _ = 512 ^ 16 * y ^ 32 := by rw [mul_pow, ← pow_mul]
      _ ≤ 64 ^ 64 * y ^ 64 :=
          mul_le_mul (by norm_num) (pow_le_pow_right₀ (by linarith) (by norm_num))
            (by positivity) (by positivity)
      _ = (64 * y) ^ 64 := (mul_pow _ _ _).symm


/-- The numeric conditions of `large_support_core` from `log n ≥ (64/(ζξ))^64`. -/
theorem large_numeric {n : ℕ} {ζ ξ τ : ℝ} (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) (hξ : 0 < ξ)
    (hξ4 : ξ ≤ 1 / 4) (hτ : 0 < τ) (hτle : τ ≤ Real.exp (-((((64 : ℕ) : ℝ) / (ζ * ξ)) ^ 64)))
    (hn : big 64 (ζ * ξ) ≤ n) :
    0 < (n : ℝ) ∧ 1 ≤ (n : ℝ) ∧ τ ≤ ζ / 2 ∧ τ ≤ ζ ^ 2 / 80 ∧ 160 / ζ ^ 2 ≤ (n : ℝ) ∧
      80 / ζ ≤ (n : ℝ) ^ ξ ∧
      (∀ k : ℕ, (k : ℝ) ≤ 2 / ζ →
        τ ≤ Real.exp (-((((16 : ℕ) : ℝ) * k / (ζ * ξ)) ^ 16)) ∧
        big 16 (ζ * ξ / ((16 : ℕ) * k)) ≤ n) := by
  have hzx : 0 < ζ * ξ := mul_pos hζ hξ
  have hzx1 : ζ * ξ ≤ 1 / 16 := by nlinarith
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = 1 / (ζ * ξ) := ⟨_, rfl⟩
  have hy16 : 16 ≤ y := by rw [hydef, le_div_iff₀ hzx]; linarith
  have hy0 : 0 < y := by linarith
  have hζy : 1 / ζ ≤ y := by
    rw [hydef]; exact div_le_div_of_nonneg_left (by norm_num) hzx (by nlinarith)
  have hξy : 1 / ξ ≤ y := by
    rw [hydef]; exact div_le_div_of_nonneg_left (by norm_num) hzx (by nlinarith)
  have e64 : ((64 : ℕ) : ℝ) / (ζ * ξ) = 64 * y := by rw [hydef]; push_cast; ring
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hΛ : (64 * y) ^ 64 ≤ Real.log n := by
    have h := (Real.le_log_iff_exp_le hn0).mpr hn
    rwa [← e64]
  set Λ := Real.log n with hΛdef
  have hb1 : 1 ≤ 64 * y := by linarith
  have hΛ2 : (64 * y) ^ 2 ≤ Λ := (pow_le_pow_right₀ hb1 (by norm_num)).trans hΛ
  have hexp : Real.exp Λ = n := by rw [hΛdef, Real.exp_log hn0]
  have hnΛ : Λ ≤ n := by have := Real.add_one_le_exp Λ; rw [hexp] at this; linarith
  have hy2 : 1 / ζ ^ 2 ≤ y ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]; exact pow_le_pow_left₀ (by positivity) hζy 2
  -- τ is tiny
  have hτy : τ ≤ 1 / (64 * y) ^ 2 := by
    rw [e64] at hτle
    refine hτle.trans ?_
    rw [Real.exp_neg, ← one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 := Real.add_one_le_exp ((64 * y) ^ 64)
    have h2 : (64 * y) ^ 2 ≤ (64 * y) ^ 64 := pow_le_pow_right₀ hb1 (by norm_num)
    linarith
  have hτ80 : τ ≤ ζ ^ 2 / 80 := by
    refine hτy.trans ?_
    have h1 : 1 / (64 * y) ^ 2 = 1 / 4096 * (1 / y ^ 2) := by field_simp; norm_num
    have h2 : 1 / y ^ 2 ≤ ζ ^ 2 := by
      have : 1 / y ≤ ζ := by
        rw [hydef, one_div_one_div]; nlinarith
      calc 1 / y ^ 2 = (1 / y) ^ 2 := by ring
        _ ≤ ζ ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    rw [h1]; nlinarith
  refine ⟨hn0, ?_, ?_, hτ80, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Λ := le_trans (by nlinarith) hΛ2
    linarith
  · have : ζ ^ 2 / 80 ≤ ζ / 2 := by nlinarith
    linarith
  · have : 160 / ζ ^ 2 ≤ (64 * y) ^ 2 := by
      have e : 160 / ζ ^ 2 = 160 * (1 / ζ ^ 2) := by ring
      rw [e]; nlinarith
    linarith
  · rw [Real.rpow_def_of_pos hn0, ← hΛdef]
    have h1 : 80 / ζ ≤ ξ * Λ := by
      have h2 : ξ * (64 * y) ^ 2 ≤ ξ * Λ := mul_le_mul_of_nonneg_left hΛ2 hξ.le
      have h3 : ξ * y = 1 / ζ := by rw [hydef]; field_simp
      have h4 : ξ * (64 * y) ^ 2 = 4096 * (1 / ζ) * y := by
        rw [show ξ * (64 * y) ^ 2 = 4096 * (ξ * y) * y by ring, h3]
      have h5 : 80 / ζ ≤ 4096 * (1 / ζ) * y := by
        have e : 80 / ζ = 80 * (1 / ζ) := by ring
        rw [e]
        have : 0 < 1 / ζ := by positivity
        nlinarith
      linarith
    have := Real.add_one_le_exp (Λ * ξ)
    nlinarith
  · exact large_numeric_k hζ hζ4 hξ hξ4 hτle hn

/-- Single-size `Cerny.Rowan.First.large_support`, from the chart data below `n^2`, a
terminal price minimizer and a selector universal at a cutoff `Kt ≥ 4/ζ`. -/
theorem large_support_core :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ ξ τ : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 0 < ξ → ξ ≤ 1 / 4 →
      0 < τ → τ ≤ Real.exp (-((K / (ζ * ξ)) ^ K)) →
      ∀ n : ℕ, big K (ζ * ξ) ≤ n →
        ∀ {ι : Type u} [Fintype ι] {A : DFA ι (Fin n)},
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          ∀ {a : List ι} {G : Stat.Draw ι} {B d : ℕ} {ρ : ℝ},
            Route A (A.fullImage a) G B d ρ → (B : ℝ) ≤ (n : ℝ) ^ (2 - 10 * ξ) →
            (d : ℝ) * (n : ℝ) ^ ξ ≤ A.rank a → ρ * (n : ℝ) ^ 4 ≤ 1 →
            a.length ≤ powerBudget n (2 - 20 * ξ) →
            (∀ v : List ι, v.length ≤ powerBudget n (2 - ξ) →
              (((A.rank a - (A.act (A.fullImage a) (v ++ a)).card : ℕ) : ℝ) ≤ τ * n)) →
          ∀ {p : ℝ} {w : List ι}, A.PriceMinimizer p w → 1 / (n : ℝ) ^ 2 ≤ p →
            p * (n : ℝ) ^ (2 - ξ / 2) ≤ 1 → p * w.length ≤ τ * n →
          ∀ {Kt : ℕ} (D : List ι), 4 ≤ ζ * Kt → Universal A D Kt →
            (((A.fullImage a) \ possible (A.fullImage a) (Null A D)).card : ℝ) ≤
              2 * ((A.fullImage a).card * ρ + 4 * d) := by
  refine ⟨64, by norm_num, ?_⟩
  intro ζ ξ τ hζ hζ4 hξ hξ4 hτ hτle n hn ι _ A hrec ht a G B d ρ g hB hd hρ ha hret
    p w hw hp1 hdisp hshort Kt D hKt hD
  obtain ⟨hn0, hn1, hτζ, hτ80, hn160, hnξ, hss⟩ := large_numeric hζ hζ4 hξ hξ4 hτ hτle hn
  have hζ1 : ζ ≤ 1 := by linarith
  have hp0 : 0 ≤ p := le_trans (by positivity) hp1
  have hrank := terminal_rank hrec.sync hτζ ht hn0 hp1 hshort
  obtain ⟨k, hk1, hk2, hratio⟩ := terminal_ratio hζ hζ1 g hB hd hρ ha hξ hw hp0 hdisp hshort
    hrank hn1 hnξ hτ80 hn160
  obtain ⟨hτk, hnk⟩ := hss k hk2
  have hKt0 : 0 < Kt := by
    rcases Nat.eq_zero_or_pos Kt with h | h
    · subst h; simp at hKt; linarith
    · exact h
  have hbudget : p * B * (n : ℝ) ^ (9 * ξ) ≤ 1 := by
    have h1 : (B : ℝ) * (n : ℝ) ^ (9 * ξ) ≤ (n : ℝ) ^ (2 - ξ / 2) := by
      calc (B : ℝ) * (n : ℝ) ^ (9 * ξ) ≤ (n : ℝ) ^ (2 - 10 * ξ) * (n : ℝ) ^ (9 * ξ) :=
            mul_le_mul_of_nonneg_right hB (by positivity)
        _ = (n : ℝ) ^ (2 - ξ) := by rw [← Real.rpow_add hn0]; ring_nf
        _ ≤ (n : ℝ) ^ (2 - ξ / 2) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc p * B * (n : ℝ) ^ (9 * ξ) = p * ((B : ℝ) * (n : ℝ) ^ (9 * ξ)) := by ring
      _ ≤ p * (n : ℝ) ^ (2 - ξ / 2) := mul_le_mul_of_nonneg_left h1 hp0
      _ ≤ 1 := hdisp
  have z : Setting A (A.fullImage a) G B d ρ a w p k Kt ζ ξ τ :=
    { connected := hrec.connected
      sync := hrec.sync
      route := g
      positive := hKt0
      cutoff := by
        have : (0 : ℝ) < Kt := by exact_mod_cast hKt0
        rw [div_le_iff₀ this]; linarith
      dense := hrank
      ratio := hratio
      slope := hp0
      price := hw.loss_image
      short := hshort
      budget := hbudget
      display := hdisp
      mix := hρ
      deficit := hd
      chart := Finset.Subset.rfl
      returns := hret }
  exact (small_support_16.{u} k ζ ξ hk1 hζ hζ1 hξ hξ4 τ hτ hτk n hnk z).2 D hD

end Cerny.Effective.B
