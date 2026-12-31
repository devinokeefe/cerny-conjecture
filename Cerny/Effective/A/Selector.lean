module

public import Cerny.Effective.A.Arith
public import Cerny.Effective.Plateau
public import Cerny.Effective.Interfaces

/-!
# The common selector at one size

`selector_core` is the single-size form of `Cerny.Rowan.selector_of_pair` on a flat last
window `[q₀, q₁]` with value `z`. Following his proof, it takes a price minimizer `b` at the
exponent `Q = 3 - θ`, reads its density and length on the window
(`DFA.PriceMinimizer.interior_rank`, `interior_length`), gets the sparse law from the interface
`SparseExplicit` at `η = 1/4`, and applies `Rowan.SelectorScale.selector`.

The window must reach close to `3`: `θ = (q₁ - q₀)/5` must exceed `3 - q₁` (so that `Q` lies
in the window) and stay below `ξ/8` (the sparse exponent). This needs `3 - q₁ ≤ (q₁ - q₀)/8`
and `3 - q₀ ≤ (ζ/K)^K`. The density errors `n^{-7w/10}` and `11 n^{-θ}` are absorbed in a
second `tol`, so the threshold contains `tol`.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny

universe u

/-- `Cerny.Scale.eventually_route_short` at one size with `b = 1/4` (threshold arithmetic). -/
theorem route_short_at {n : ℕ} (hn : 13 ≤ (n : ℝ) ^ (1 / 8 : ℝ))
    (hidx : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (1 / 8 : ℝ) ∧ n ≤ 2 ^ (2 ^ i)) (hn' : 0 < n) :
    13 * Nat.clog 2 n * n ^ 2 ≤ powerBudget n (2 + 1 / 4) := by
  obtain ⟨i, hi, ht⟩ := hidx
  have hc : (Nat.clog 2 n : ℝ) ≤ (2 : ℝ) ^ i := by
    exact_mod_cast Nat.clog_le_of_le_pow ht
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hn (hc.trans hi) (by positivity) (by positivity)) (sq_nonneg _)).trans_eq ?_
  rw [← Real.rpow_add hp, ← Real.rpow_two, ← Real.rpow_add hp]
  norm_num

/-- A slow synchronizing automaton has rank density at least `ζ` at every length
`⌊n^q⌋ ≤ ζ n^3 / 2` (from `DFA.resetThreshold_le_rank`). -/
theorem le_prof_of_slow {ι : Type u} {n : ℕ} {A : DFA ι (Fin n)} (hs : A.Synchronizing)
    {ζ q : ℝ} (hrt : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold) (hq : (n : ℝ) ^ q ≤ ζ * (n : ℝ) ^ 3 / 2)
    (hn : 0 < n) : ζ ≤ prof A q := by
  obtain ⟨v, hv, hr⟩ := A.exists_minRank (powerBudget n q)
  have h1 := A.resetThreshold_le_rank hs v
  rw [Fintype.card_fin] at h1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrk : 1 ≤ A.rank v := A.rank_pos v
  have h2 : (2 * n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast DFA.twice_choose_two_le n
  have hv' : (v.length : ℝ) ≤ (n : ℝ) ^ q :=
    (Nat.cast_le.mpr hv).trans (Nat.floor_le (by positivity))
  have h3 : (A.resetThreshold : ℝ) ≤ v.length + ((A.rank v : ℝ) - 1) * n.choose 2 := by
    have := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast [Nat.cast_sub hrk] at this
    exact this
  have hr1 : (0 : ℝ) ≤ (A.rank v : ℝ) - 1 := by
    have : (1 : ℝ) ≤ A.rank v := by exact_mod_cast hrk
    linarith
  have h4 : ((A.rank v : ℝ) - 1) * n.choose 2 ≤ ((A.rank v : ℝ) - 1) * ((n : ℝ) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hr1
  have h5 : ζ * (n : ℝ) ^ 3 / 2 ≤ ((A.rank v : ℝ) - 1) * ((n : ℝ) ^ 2 / 2) := by linarith
  have h6 : ζ * n ≤ (A.rank v : ℝ) - 1 := by
    have e : ζ * (n : ℝ) ^ 3 / 2 = (ζ * n) * ((n : ℝ) ^ 2 / 2) := by ring
    rw [e] at h5
    exact le_of_mul_le_mul_right h5 (by positivity)
  unfold prof DFA.rankR
  rw [← hr, le_div_iff₀ hn0]
  linarith

/-- The fan-free part of the constant: `(ζ/K)^K ≤ (5/8) ξ_S` for `K = 16 KS + 200`, where
`ξ_S = (ζ/2 · ζ · (1/4) / KS)^KS` is the sparse exponent at `η = 1/4`. -/
theorem selector_poly_le {KS : ℕ} (hKS : 0 < KS) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) :
    (ζ / ((16 * KS + 200 : ℕ) : ℝ)) ^ (16 * KS + 200) ≤
      5 / 8 * (ζ / 2 * ζ * (1 / 4) / KS) ^ KS := by
  set K := 16 * KS + 200 with hK
  have hKS1 : (1 : ℝ) ≤ KS := by exact_mod_cast hKS
  have hKr : (K : ℝ) = 16 * KS + 200 := by rw [hK]; push_cast; ring
  have hK0 : (0 : ℝ) < K := by rw [hKr]; positivity
  set y := ζ / (K : ℝ) with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 1 / 800 := by
    rw [hy, div_le_iff₀ hK0, hKr]; linarith only [hζ1, hKS1]
  have hy2 : y ^ 2 ≤ ζ / 2 * ζ * (1 / 4) / KS := by
    rw [hy, div_pow, div_le_div_iff₀ (by positivity) (by positivity), hKr]
    have h8 : (8 : ℝ) * KS ≤ (16 * KS + 200) ^ 2 := by
      have e : ((16 : ℝ) * KS + 200) ^ 2 = (16 * KS + 200) * (16 * KS + 200) := sq _
      rw [e]; nlinarith only [hKS1]
    have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg ζ)
    have e2 : ζ / 2 * ζ * (1 / 4) * (16 * (KS : ℝ) + 200) ^ 2 =
        ζ ^ 2 * (16 * KS + 200) ^ 2 / 8 := by ring
    rw [e2]; linarith only [h9]
  have hsplit : K = 2 * KS + (14 * KS + 200) := by rw [hK]; ring
  rw [hsplit, pow_add, pow_mul]
  have h1 : (y ^ 2) ^ KS ≤ (ζ / 2 * ζ * (1 / 4) / KS) ^ KS := pow_le_pow_left₀ (by positivity) hy2 _
  have h2 : y ^ (14 * KS + 200) ≤ y := pow_le_self_of_le_one hy0.le (by linarith) (by omega)
  have p1 : 0 ≤ (ζ / 2 * ζ * (1 / 4) / KS) ^ KS := by positivity
  calc (y ^ 2) ^ KS * y ^ (14 * KS + 200) ≤ (ζ / 2 * ζ * (1 / 4) / KS) ^ KS * (1 / 800) :=
        mul_le_mul h1 (h2.trans hy1) (by positivity) p1
    _ ≤ 5 / 8 * (ζ / 2 * ζ * (1 / 4) / KS) ^ KS := by linarith only [p1]

/-- `Cerny.Rowan.selector_of_pair` at one size, on a flat last window `[q₀, q₁]` with value
`z` that reaches close to `3`. -/
theorem selector_core {KS : ℕ} (hKS : 0 < KS) (hS : SparseExplicit.{u} KS) :
    ∀ ζ s tol : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 0 < s → s ≤ 1 / 4 → 0 < tol →
      tol ≤ (s / ((16 * KS + 200 : ℕ) : ℝ)) ^ (16 * KS + 200) → ∀ Kt : ℕ, 1 ≤ Kt →
      ∀ n : ℕ, big (16 * KS + 200) (tol * s / Kt) ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          ∀ q₀ q₁ z c : ℝ, q₀ < q₁ → q₁ < 3 → 3 - q₁ ≤ c * (q₁ - q₀) → c ≤ 1 / 8 →
            3 - q₀ ≤ (ζ / ((16 * KS + 200 : ℕ) : ℝ)) ^ (16 * KS + 200) → s ≤ q₁ - q₀ →
            (∀ h, q₀ ≤ h → h ≤ q₁ → |prof A h - z| ≤ tol) →
            ∃ θ : ℝ, (s / ((16 * KS + 200 : ℕ) : ℝ)) ^ (16 * KS + 200) ≤ θ ∧
              ∃ D : List ι, |(A.rank D : ℝ) / n - z| ≤ 2 * tol ∧
                (D.length : ℝ) ≤ (n : ℝ) ^ (3 - θ) ∧ Rowan.Universal A D Kt := by
  intro ζ s tol hζ hζ1 hs hs1 htol htolK Kt hKt n hn ι _ A hrec hrt q₀ q₁ z c hq hq3 hfin hc
    hclose hsw hflat
  set K := 16 * KS + 200 with hK
  have hK2 : 2 ≤ K := by omega
  have hKS1 : (1 : ℝ) ≤ KS := by exact_mod_cast hKS
  have hKr : (K : ℝ) = 16 * KS + 200 := by rw [hK]; push_cast; ring
  have hK200 : (200 : ℝ) ≤ K := by rw [hKr]; linarith
  have hK0 : (0 : ℝ) < K := by linarith
  set w := q₁ - q₀ with hw_def
  have hw0 : 0 < w := by rw [hw_def]; linarith only [hq]
  -- the window is short and close to 3
  set ε₀ := (ζ / (K : ℝ)) ^ K with hε₀
  have hζK : ζ / (K : ℝ) ≤ 1 / 800 := by rw [div_le_iff₀ hK0]; linarith only [hζ1, hK200]
  have hε₀ζ : ε₀ ≤ ζ / K := pow_le_self_of_le_one (by positivity) (by linarith) (by omega)
  have hwε : w < ε₀ := by linarith only [hclose, hq3]
  have hsε : s < ε₀ := by linarith only [hsw, hwε]
  have hsK : s / (K : ℝ) ≤ 1 := by rw [div_le_one hK0]; linarith only [hs1, hK200]
  have htol2 : tol ≤ (s / K) ^ 2 := htolK.trans (pow_le_pow_of_le_one (by positivity) hsK hK2)
  have htols : tol ≤ s / K := htolK.trans (pow_le_self_of_le_one (by positivity) hsK (by omega))
  have hsζ : s ≤ ζ / 200 := by
    have : ζ / (K : ℝ) ≤ ζ / 200 := div_le_div_of_nonneg_left hζ.le (by norm_num) hK200
    linarith only [hsε, hε₀ζ, this]
  have htolζ : tol ≤ ζ / 40000 := by
    have h1 : s / (K : ℝ) ≤ s / 200 := div_le_div_of_nonneg_left hs.le (by norm_num) hK200
    linarith only [htols, h1, hsζ]
  have htol1 : tol ≤ 1 / 1000 := by linarith only [htolζ, hζ1]
  -- the selector exponent θ = w/5 and the sparse exponent ξ
  set θ := w / 5 with hθ_def
  have hθ0 : 0 < θ := by rw [hθ_def]; positivity
  set ξ := (ζ / 2 * ζ * (1 / 4) / KS) ^ KS with hξ_def
  have hpoly := selector_poly_le hKS hζ hζ1
  have hθξ : 8 * θ ≤ ξ := by
    rw [← hK, ← hε₀] at hpoly; rw [hθ_def]; linarith only [hpoly, hwε]
  have hξ0 : 0 < ξ := by rw [hξ_def]; positivity
  have hθξ' : θ ≤ ξ := by linarith only [hθξ, hθ0]
  have hθ100 : θ ≤ 1 / 100 := by
    rw [hθ_def]; linarith only [hwε, hε₀ζ, hζK]
  -- the threshold
  set ηb := tol * s / Kt with hηb
  have hKt1 : (1 : ℝ) ≤ Kt := by exact_mod_cast hKt
  have hηb0 : 0 < ηb := by rw [hηb]; positivity
  have hηbt : ηb ≤ tol * s := by rw [hηb]; exact div_le_self (by positivity) hKt1
  have hts : tol * s ≤ tol := mul_le_of_le_one_right htol.le (by linarith only [hs1])
  have hηb1 : ηb ≤ 1 := by linarith only [hηbt, hts, htol1]
  have hηb2 : ηb ^ 2 ≤ tol * s * (tol * s) := by
    rw [sq]; exact mul_le_mul hηbt hηbt hηb0.le (by positivity)
  have E2 : ∀ s' M : ℝ, 0 < s' → ηb ^ 2 * M ≤ s' → Real.exp M ≤ (n : ℝ) ^ s' :=
    fun s' M hs' h => exp_le_rpow_of_big_sq hK2 hηb0 hηb1 hs' h hn
  have C2 : ∀ s' M : ℝ, 0 < s' → ηb ^ 2 * M ≤ s' → M ≤ (n : ℝ) ^ s' :=
    fun s' M hs' h => (le_exp_self M).trans (E2 s' M hs' h)
  have Lg : ∀ s' M : ℝ, 0 < s' → s' ≤ 1 → 1 ≤ M → ηb ≤ s' / M → M * Real.log n < (n : ℝ) ^ s' :=
    fun s' M hs' hs1' hM h => log_lt_rpow_of_big_le hK2 hηb0 hs' hs1' hM h hn
  have C : ∀ s' M : ℝ, 0 < s' → 0 ≤ M → (tol * s) * (tol * s) * M ≤ s' → M ≤ (n : ℝ) ^ s' :=
    fun s' M hs' hM h => C2 s' M hs' ((mul_le_mul_of_nonneg_right hηb2 hM).trans h)
  have hts0 : 0 < tol * s := by positivity
  have hts1 : tol * s ≤ 1 / 1000 := by linarith only [hts, htol1]
  have htsζ : tol * s ≤ ζ / 160000 := by
    have : tol * s ≤ tol * (1 / 4) := mul_le_mul_of_nonneg_left hs1 htol.le
    linarith only [this, htolζ]
  have hts_s : tol * s ≤ s / 1000 := by
    have := mul_le_mul_of_nonneg_right htol1 hs.le; linarith only [this]
  have htt : tol * s * (tol * s) ≤ s / 1000000 := by
    have := mul_le_mul hts_s hts1 hts0.le (by positivity); linarith only [this]
  have httζ : tol * s * (tol * s) ≤ s * ζ / 160000000 := by
    have := mul_le_mul hts_s htsζ hts0.le (by positivity); linarith only [this]
  have htss : tol * s * s ≤ s / 4000 := by
    have h1 := mul_le_mul_of_nonneg_left hs1 hts0.le
    linarith only [h1, hts_s]
  have hsζw : s * ζ ≤ w * ζ := mul_le_mul_of_nonneg_right hsw hζ.le
  -- small sizes and `Kt < ζ n`
  have hnK : 2 * Kt / ζ ≤ (n : ℝ) := by
    have h := C2 1 (2 * Kt / ζ) one_pos (by
      rw [hηb, div_pow, div_mul_div_comm, div_le_one (by positivity)]
      have hK2' : (Kt : ℝ) ≤ (Kt : ℝ) ^ 2 := by nlinarith only [hKt1]
      have h3 : (tol * s) ^ 2 * 2 ≤ ζ := by nlinarith only [hts0, hts1, htsζ]
      nlinarith only [h3, hK2', hKt1, hζ, hts0])
    rwa [Real.rpow_one] at h
  have hKtn : (Kt : ℝ) < ζ * n := by
    have := (div_le_iff₀' hζ).mp hnK
    linarith only [this, hKt1]
  have hζn : 1 ≤ ζ * (n : ℝ) := by linarith only [hKtn, hKt1]
  have hn1 : (1 : ℝ) ≤ n := by
    have : ζ * (n : ℝ) ≤ n := by
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith only [this, hζ1]
    linarith only [this, hζn]
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  have hn2 : (2 : ℝ) ≤ n := by
    have : 2 * (Kt : ℝ) / ζ ≥ 8 := by
      rw [ge_iff_le, le_div_iff₀ hζ]; nlinarith only [hKt1, hζ1]
    linarith only [this, hnK]
  have hn2' : 2 ≤ n := by exact_mod_cast hn2
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) ≤ n := by
      have : 2 * (Kt : ℝ) / ζ ≥ 8 := by
        rw [ge_iff_le, le_div_iff₀ hζ]; nlinarith only [hKt1, hζ1]
      linarith only [this, hnK]
    exact_mod_cast this
  have hcong := hrec.largeCongruences hζ hζn
  -- the window points
  have hw5 : 3 - q₁ ≤ w / 8 := by
    have := mul_le_mul_of_nonneg_right hc hw0.le
    linarith only [hfin, this]
  set Q := 3 - θ with hQ_def
  set a := q₀ + w / 10 with ha_def
  have hq₀2 : 2 ≤ q₀ := by linarith only [hclose, hε₀ζ, hζK]
  have hdQ : 3 * w / 40 ≤ q₁ - Q := by rw [hQ_def, hθ_def]; linarith only [hw5]
  have hQa : 7 * w / 10 ≤ Q - a := by
    rw [hQ_def, hθ_def, ha_def]; linarith only [hw_def, hq3]
  have haθ : a + w / 10 ≤ 3 - 4 * θ := by
    rw [hθ_def, ha_def]; linarith only [hw_def, hq3]
  -- the size conditions
  have h40 : 40 ≤ (n : ℝ) ^ (q₁ - Q) := by
    refine (C (3 * w / 40) 40 (by positivity) (by norm_num) ?_).trans
      (Real.rpow_le_rpow_of_exponent_le hn1 hdQ)
    linarith only [htt, hsw, hs]
  have hq0n : (n : ℝ) ^ q₀ ≤ ζ * (n : ℝ) ^ 3 / 2 := by
    have h := C w (2 / ζ) hw0 (by positivity) (by
      have e : tol * s * (tol * s) * (2 / ζ) = 2 * (tol * s) * (tol * s) / ζ := by ring
      rw [e, div_le_iff₀ hζ]
      linarith only [httζ, hsζw, (mul_pos hs hζ).le])
    have e : (n : ℝ) ^ q₀ = (n : ℝ) ^ (3 : ℝ) / (n : ℝ) ^ (3 - q₀) := by
      rw [← Real.rpow_sub hn0]; ring_nf
    have hmono : (n : ℝ) ^ w ≤ (n : ℝ) ^ (3 - q₀) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hw_def, hq3])
    rw [e, div_le_iff₀ (by positivity)]
    have h3 : ((n : ℝ) ^ (3 : ℝ)) = (n : ℝ) ^ 3 := by norm_cast
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left (h.trans hmono)
      (by positivity : (0 : ℝ) ≤ ζ * (n : ℝ) ^ 3 / 2)
    have e5 : ζ * (n : ℝ) ^ 3 / 2 * (2 / ζ) = (n : ℝ) ^ 3 := by field_simp
    linarith only [h4, e5]
  have hlen18 : 18 * Real.log n < (n : ℝ) ^ (w / 10) :=
    Lg (w / 10) 18 (by positivity) (by linarith only [hwε, hε₀ζ, hζK]) (by norm_num) (by
      rw [le_div_iff₀ (by norm_num)]
      linarith only [hηbt, hts_s, hsw, hs])
  have herr1 : 1 / tol ≤ (n : ℝ) ^ (7 * w / 10) :=
    C _ _ (by positivity) (by positivity) (by
      have e : tol * s * (tol * s) * (1 / tol) = tol * s * s := by field_simp
      rw [e]; linarith only [htss, hsw, hs])
  have herr2 : 11 / tol ≤ (n : ℝ) ^ θ :=
    C _ _ hθ0 (by positivity) (by
      have e : tol * s * (tol * s) * (11 / tol) = 11 * (tol * s) * s := by field_simp
      rw [e, hθ_def]; linarith only [htss, hsw, hs])
  have h1000 : 1000 ≤ (n : ℝ) ^ θ :=
    C _ _ hθ0 (by norm_num) (by rw [hθ_def]; linarith only [htt, hsw, hs])
  have h2000 : 2000 / ζ ≤ (n : ℝ) ^ θ :=
    C _ _ hθ0 (by positivity) (by
      have e : tol * s * (tol * s) * (2000 / ζ) = 2000 * (tol * s) * (tol * s) / ζ := by ring
      rw [e, div_le_iff₀ hζ, hθ_def]
      linarith only [httζ, hsζw, (mul_pos hs hζ).le])
  have hdense : 1000 ≤ (n : ℝ) ^ θ * (ζ / 2) := by
    rw [div_le_iff₀ hζ] at h2000; linarith only [h2000]
  have h13 : 13 ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    C _ _ (by norm_num) (by norm_num) (by linarith only [htt, hs1])
  have hidx := exists_double_index hn3 (Lg (1 / 8) 6 (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [hηbt, hts1]))
  have hroute := route_short_at h13 hidx (by omega)
  have hbigS : big KS (ζ / 2 * ζ * (1 / 4) / KS) ≤ n := by
    have hsK2 : s / (K : ℝ) ≤ ζ / K / K := div_le_div_of_nonneg_right (by linarith only [hsε, hε₀ζ])
      hK0.le
    have h2 : (s / (K : ℝ)) ^ 2 ≤ (ζ / K / K) ^ 2 := pow_le_pow_left₀ (by positivity) hsK2 2
    have hK4 : (8 : ℝ) * KS ≤ (K : ℝ) ^ 4 := by
      have h1 : (8 : ℝ) * KS ≤ K := by rw [hKr]; linarith only [hKS1]
      have h2 : (K : ℝ) ≤ (K : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ K := by linarith only [hK200]
        calc (K : ℝ) = (K : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (K : ℝ) ^ 4 := pow_le_pow_right₀ this (by norm_num)
      linarith only [h1, h2]
    have e1 : (ζ / K / K) ^ 2 = ζ ^ 2 / (K : ℝ) ^ 4 := by ring
    have e2 : ζ / 2 * ζ * (1 / 4) / KS = ζ ^ 2 / (8 * KS) := by ring
    have h3 : ζ ^ 2 / (K : ℝ) ^ 4 ≤ ζ ^ 2 / (8 * KS) :=
      div_le_div_of_nonneg_left (sq_nonneg ζ) (by positivity) hK4
    refine (big_le_big hKS (by omega) hηb0 ?_ ?_).trans hn
    · rw [e2]; linarith only [hηbt, hts, htol2, h2, e1, h3]
    · rw [div_le_one (by positivity)]; nlinarith only [hζ1, hζ, hKS1]
  -- densities on the window
  have hprof0 : ζ ≤ prof A q₀ := le_prof_of_slow hrec.sync hrt hq0n (by omega)
  have haw : a ≤ q₁ := by rw [ha_def]; linarith only [hw_def, hw0]
  have hfl0 := abs_le.mp (hflat q₀ le_rfl hq.le)
  have hfla := abs_le.mp (hflat a (by rw [ha_def]; linarith only [hw0]) haw)
  have hfld := abs_le.mp (hflat q₁ hq.le le_rfl)
  -- the price minimizer at the exponent `Q = 3 - θ`
  obtain ⟨b, hb⟩ := A.exists_priceMinimizer (p := (n : ℝ) ^ (-2 + θ)) (by positivity)
  have hopt : A.PriceMinimizer ((n : ℝ) ^ (1 - Q)) b := by
    have e : (1 : ℝ) - Q = -2 + θ := by rw [hQ_def]; ring
    rw [e]; exact hb
  have hq1 : (1 : ℝ) ≤ q₁ := by linarith only [hq₀2, hq]
  obtain ⟨hr1, hr2⟩ := DFA.PriceMinimizer.interior_rank (a := a) hopt hn2 hq1 h40
  change prof A q₁ ≤ _ at hr1
  change _ ≤ prof A a + _ at hr2
  have hsmall : 64 * (A.rankR (powerBudget n a) - A.rankR (powerBudget n q₁)) ≤
      A.rankR (powerBudget n q₁) / 2 := by
    have ea : A.rankR (powerBudget n a) = prof A a * n := by unfold prof; field_simp
    have ed : A.rankR (powerBudget n q₁) = prof A q₁ * n := by unfold prof; field_simp
    rw [ea, ed]
    have h1 : prof A a - prof A q₁ ≤ 2 * tol := by linarith only [hfla, hfld]
    have h2 : 260 * tol ≤ prof A q₁ := by linarith only [hfld, hfl0, hprof0, htolζ, hζ]
    have h3 : 64 * (prof A a - prof A q₁) ≤ prof A q₁ / 2 := by linarith only [h1, h2, htol]
    have := mul_le_mul_of_nonneg_right h3 hn0.le
    linarith only [this]
  have hlenb := DFA.PriceMinimizer.interior_length (a := a) hopt hrec.connected hn2
    (by rw [ha_def]; linarith only [hq₀2, hw0]) haw (by rw [hQ_def]; linarith only [hθ0]) h40 hsmall
  have hb_len : (b.length : ℝ) ≤ (n : ℝ) ^ (3 - 4 * θ) := by
    have hl2 := half_lt_log_two
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have h9 : 9 * (Real.log n / Real.log 2) ≤ 18 * Real.log n := by
      rw [div_eq_mul_inv, ← mul_assoc]
      have : (Real.log 2)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith only [hl2]) (by norm_num)]; linarith only [hl2]
      nlinarith only [this, hlog0]
    have hpa : (0 : ℝ) ≤ (n : ℝ) ^ a := by positivity
    calc (b.length : ℝ) ≤ 9 * (Real.log n / Real.log 2) * (n : ℝ) ^ a := hlenb
      _ ≤ (n : ℝ) ^ (w / 10) * (n : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right (h9.trans hlen18.le) hpa
      _ = (n : ℝ) ^ (a + w / 10) := by rw [← Real.rpow_add hn0]; ring_nf
      _ ≤ (n : ℝ) ^ (3 - 4 * θ) := Real.rpow_le_rpow_of_exponent_le hn1 haθ
  -- the density of `b`
  have hbd : ζ / 2 * n ≤ (A.rank b : ℝ) := by
    have h1 : ζ / 2 ≤ prof A q₁ := by linarith only [hfld, hfl0, hprof0, htolζ, hζ]
    have h2 := h1.trans hr1
    rw [le_div_iff₀ hn0] at h2; exact h2
  -- the sparse law
  obtain ⟨F, hF, hsp⟩ := hS (1 / 4) (ζ / 2) ζ (by positivity) (by linarith only [hζ1]) hζ
    (by linarith only [hζ1]) (by norm_num) (by norm_num) n hbigS ι A (A.fullImage b)
    hrec.connected hrec.sync hcong (by simpa only [DFA.rank] using hbd)
    (fun v => (hb.loss_image v).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hθξ'])) (Nat.cast_nonneg _)))
  -- the selector
  have sc : Rowan.SelectorScale n (ζ / 2) θ ξ := ⟨hn2', h1000, hdense, hθ100, hθξ, hθ0, hroute⟩
  obtain ⟨D, hD, hDl, hDr, hDr'⟩ := sc.selector hrec.connected hrec.sync hcong hKtn hbd hb hb_len
    hF hsp
  refine ⟨θ, ?_, D, ?_, hDl, hD⟩
  · have h1 : (s / (K : ℝ)) ^ K ≤ s / K := pow_le_self_of_le_one (by positivity) hsK (by omega)
    have h2 : s / (K : ℝ) ≤ s / 5 := div_le_div_of_nonneg_left hs.le (by norm_num)
      (by linarith only [hK200])
    rw [hθ_def]; linarith only [h1, h2, hsw]
  · have hQa' : (n : ℝ) ^ (7 * w / 10) ≤ (n : ℝ) ^ (Q - a) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hQa
    have e1 : 1 / (n : ℝ) ^ (Q - a) ≤ tol := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ htol).mp (herr1.trans hQa')
      linarith only [this]
    have e2 : 11 * ((n : ℝ) / (n : ℝ) ^ θ) / n ≤ tol := by
      have e : 11 * ((n : ℝ) / (n : ℝ) ^ θ) / n = 11 / (n : ℝ) ^ θ := by field_simp
      rw [e, div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ htol).mp herr2
      linarith only [this]
    have hDb : (A.rank D : ℝ) / n ≤ (A.rank b : ℝ) / n := div_le_div_of_nonneg_right hDr hn0.le
    have hDb' : (A.rank b : ℝ) / n - 11 * ((n : ℝ) / (n : ℝ) ^ θ) / n ≤ (A.rank D : ℝ) / n := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith only [hDr']) hn0.le
    rw [abs_le]; constructor <;> linarith only [hDb, hDb', hr1, hr2, e1, e2, hfla, hfld]

end Cerny.Effective
