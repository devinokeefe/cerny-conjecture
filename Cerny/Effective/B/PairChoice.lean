module

public import Cerny.Effective.B.Fans

/-!
# Pair choices at one size (core of `pair_choice_at`)

The single-size form of `Cerny.Short.eventual_pair`. The protected target is the image of
a price-`(4/ζ)/n²` minimizer `w`. By the rank floor (`resetThreshold_minRank_real`) and the
comparison with the empty word, `|w| ≤ ζn³/4` and `rank w ≥ 3ζn/2`. Its losses are at most
`(4/ζ)(|v| + |b|)/n²`, and it is protected at length `n^{1+τ}` once `n^{1-τ} > 4/ζ`. Then
`Cerny.Short.pair_choice` applies with the fans of `fans_explicit_64` at density `ζ`.

The core needs `s ≤ ζ`: the size threshold `big K s` must cover the fan threshold at
density `ζ`. The fans are taken at slack `min σ (1/2)`, so the target needs protection
only at `n^{3/2}`, and are then lengthened to `n^{1+σ}`.
-/

@[expose] public section

namespace Cerny.Effective.B

open Cerny Cerny.Short

universe u

/-- The image of a price-`(4/ζ)/n²` minimizer of a slow automaton has rank at least `3ζn/2`. -/
theorem price_image_rank {ι : Type u} {n : ℕ} {A : DFA ι (Fin n)} (hs : A.Synchronizing)
    {ζ : ℝ} (hζ : 0 < ζ) (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold) (hn : 0 < (n : ℝ))
    {w : List ι} (hw : A.PriceMinimizer (4 / ζ / (n : ℝ) ^ 2) w) :
    3 / 2 * ζ * n ≤ A.rank w := by
  have h1 := A.resetThreshold_minRank_real hs w.length
  have h2 : (A.minRank w.length : ℝ) ≤ A.rank w := by exact_mod_cast A.minRank_le le_rfl
  have h3 := hw []
  simp only [DFA.rank_nil, Fintype.card_fin, List.length_nil, Nat.cast_zero, mul_zero,
    add_zero] at h3
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  -- |w| ≤ ζ n³ / 4
  have hlen : (w.length : ℝ) ≤ ζ * (n : ℝ) ^ 3 / 4 := by
    have hr0 : (0 : ℝ) ≤ A.rank w := Nat.cast_nonneg _
    have h4 : 4 / ζ / (n : ℝ) ^ 2 * w.length ≤ n := by linarith
    have e : 4 / ζ / (n : ℝ) ^ 2 * w.length = 4 * w.length / (ζ * (n : ℝ) ^ 2) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at h4
    have e2 : ζ * (n : ℝ) ^ 3 / 4 = (n * (ζ * (n : ℝ) ^ 2)) / 4 := by ring
    rw [e2]
    linarith
  have h5 : 2 * (ζ * (n : ℝ) ^ 3) ≤ 2 * w.length + (A.rank w : ℝ) * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h2 hn2.le
    linarith
  have h6 : 3 / 2 * ζ * n * (n : ℝ) ^ 2 ≤ (A.rank w : ℝ) * (n : ℝ) ^ 2 := by
    have e : 3 / 2 * ζ * n * (n : ℝ) ^ 2 = 2 * (ζ * (n : ℝ) ^ 3) - 2 * (ζ * (n : ℝ) ^ 3 / 4) := by
      ring
    rw [e]; linarith
  exact le_of_mul_le_mul_right h6 hn2

/-- Single-size `Cerny.Short.eventual_pair` for a word `b` of length at most `n^{3-s}`. -/
theorem pair_choice_core :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ s σ : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 0 < s → s ≤ ζ → s ≤ σ →
      ∀ n : ℕ, big K s ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          ∀ b : List ι, (b.length : ℝ) ≤ (n : ℝ) ^ (3 - s) →
            PairChoice A b (n ^ 2) (powerBudget n (1 + σ)) := by
  refine ⟨256, by norm_num, ?_⟩
  intro ζ s σ hζ hζ4 hs hsζ hsσ n hn ι _ A hrec ht b hb
  have hs1 : s ≤ 1 / 4 := by linarith
  -- the fans are taken at slack τ = min σ (1/2) and lengthened to n^{1+σ}
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = min σ (1 / 2) := ⟨_, rfl⟩
  have hτσ : τ ≤ σ := by rw [hτdef]; exact min_le_left _ _
  have hτ2 : τ ≤ 1 / 2 := by rw [hτdef]; exact min_le_right _ _
  have hsτ : s ≤ τ := by rw [hτdef]; exact le_min hsσ (by linarith)
  have hσ0 : 0 < τ := by linarith
  have hσ1 : τ ≤ 1 := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hn1' : (1 : ℝ) ≤ n := by
    have : (1 : ℝ) ≤ big 256 s := Real.one_le_exp (by positivity)
    linarith
  -- the size threshold: log n ≥ (256/s)^256
  have hΛ : (256 / s) ^ 256 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hn
  set Λ := Real.log n with hΛdef
  have hb1 : 1 ≤ 256 / s := by rw [le_div_iff₀ hs]; linarith
  have hΛ3 : 256 ^ 3 / s ^ 3 ≤ Λ := by
    have h := pow_le_pow_right₀ hb1 (show 3 ≤ 256 by norm_num)
    rw [div_pow] at h
    linarith
  have hs3 : 0 < s ^ 3 := by positivity
  have hsΛ : 256 ^ 3 / s ^ 2 ≤ s * Λ := by
    have h := mul_le_mul_of_nonneg_left hΛ3 hs.le
    have e : s * (256 ^ 3 / s ^ 3) = 256 ^ 3 / s ^ 2 := by field_simp
    linarith
  -- n^s ≥ 256³/s² ≥ 128/ζ²
  have hns : 256 ^ 3 / s ^ 2 ≤ (n : ℝ) ^ s := by
    rw [Real.rpow_def_of_pos hn0, ← hΛdef]
    have := Real.add_one_le_exp (Λ * s)
    nlinarith
  have hζs2 : 128 / ζ ^ 2 ≤ 256 ^ 3 / s ^ 2 := by
    have h1 : 128 / ζ ^ 2 ≤ 128 / s ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hs.le hsζ 2)
    have h2 : 128 / s ^ 2 ≤ 256 ^ 3 / s ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hn128 : 128 / ζ ^ 2 ≤ (n : ℝ) ^ s := hζs2.trans hns
  have hζ1 : ζ ≤ 1 := by linarith
  have h4ζ : 4 / ζ < (n : ℝ) ^ s := by
    have : 4 / ζ < 128 / ζ ^ 2 := by
      rw [div_lt_div_iff₀ hζ (by positivity)]; nlinarith
    linarith
  have hζn : 1 ≤ ζ * n := by
    have hsn : (n : ℝ) ^ s ≤ n := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1' (by linarith : s ≤ 1)
    have : 4 / ζ ≤ n := by linarith
    rw [div_le_iff₀ hζ] at this
    linarith
  -- the protected target
  set p := 4 / ζ / (n : ℝ) ^ 2 with hpdef
  have hp0 : 0 ≤ p := by positivity
  obtain ⟨w, hw⟩ := A.exists_priceMinimizer hp0
  set R := A.fullImage w with hRdef
  have hRc : 3 / 2 * ζ * n ≤ R.card := price_image_rank hrec.sync hζ ht hn0 hw
  have hprot : A.Protected R ⌊(n : ℝ) ^ (1 + τ)⌋₊ := by
    apply hw.protected_image hp0
    have h1 : p * (⌊(n : ℝ) ^ (1 + τ)⌋₊ : ℝ) ≤ p * (n : ℝ) ^ (1 + τ) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hp0
    have h2 : p * (n : ℝ) ^ (1 + τ) = 4 / ζ / (n : ℝ) ^ (1 - τ) := by
      rw [hpdef]
      have e : (n : ℝ) ^ (1 + τ) * (n : ℝ) ^ (1 - τ) = (n : ℝ) ^ 2 := by
        rw [← Real.rpow_add hn0]; norm_num
      field_simp
      rw [← e]
    have h3 : (n : ℝ) ^ s ≤ (n : ℝ) ^ (1 - τ) :=
      Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
    have h4 : 4 / ζ / (n : ℝ) ^ (1 - τ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  -- losses on the target
  have hloss : ∀ v : List ι, v.length ≤ n ^ 2 →
      (R.card : ℝ) - (A.act R (v ++ b)).card ≤ ζ * n / 16 := by
    intro v hv
    refine (hw.loss_image (v ++ b)).trans ?_
    rw [List.length_append, Nat.cast_add]
    have hv' : (v.length : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hv
    have hbn : (b.length : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (1 - s) := by
      rw [← Real.rpow_two, ← Real.rpow_add hn0]
      exact hb.trans_eq (by ring_nf)
    have hns1 : 1 ≤ (n : ℝ) ^ (1 - s) := Real.one_le_rpow hn1' (by linarith)
    have hsum : (v.length : ℝ) + b.length ≤ 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (1 - s) := by
      nlinarith [pow_pos hn0 2]
    have hpn : p * (2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (1 - s)) = 8 / ζ * (n : ℝ) ^ (1 - s) := by
      rw [hpdef]; field_simp; ring
    have hkey : 8 / ζ * (n : ℝ) ^ (1 - s) ≤ ζ * n / 16 := by
      have e : (n : ℝ) ^ (1 - s) * (n : ℝ) ^ s = n := by
        rw [← Real.rpow_add hn0]; norm_num
      have hpos : 0 < (n : ℝ) ^ s := by positivity
      have h1 : 128 ≤ ζ ^ 2 * (n : ℝ) ^ s := by
        rw [div_le_iff₀ (by positivity)] at hn128; linarith
      have h2 : 8 / ζ * (n : ℝ) ^ (1 - s) * (16 * ζ * (n : ℝ) ^ s) = 128 * n := by
        have : 8 / ζ * (n : ℝ) ^ (1 - s) * (16 * ζ * (n : ℝ) ^ s) =
            128 * ((n : ℝ) ^ (1 - s) * (n : ℝ) ^ s) := by field_simp; ring
        rw [this, e]
      have h3 : 8 / ζ * (n : ℝ) ^ (1 - s) * (16 * ζ * (n : ℝ) ^ s) ≤
          ζ * n / 16 * (16 * ζ * (n : ℝ) ^ s) := by
        rw [h2]
        have : ζ * n / 16 * (16 * ζ * (n : ℝ) ^ s) = (ζ ^ 2 * (n : ℝ) ^ s) * n := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right h1 hn0.le
      exact le_of_mul_le_mul_right h3 (by positivity)
    calc p * ((v.length : ℝ) + b.length) ≤ p * (2 * (n : ℝ) ^ 2 * (n : ℝ) ^ (1 - s)) :=
          mul_le_mul_of_nonneg_left hsum hp0
      _ = 8 / ζ * (n : ℝ) ^ (1 - s) := hpn
      _ ≤ ζ * n / 16 := hkey
  -- the fan threshold
  have hfan_big : big 64 (ζ * ζ * τ / 64) ≤ n := by
    refine le_trans ?_ hn
    have hs3' : s ^ 3 ≤ ζ * ζ * τ := by
      have : s * s ≤ ζ * ζ := mul_le_mul hsζ hsζ hs.le hζ.le
      calc s ^ 3 = s * s * s := by ring
        _ ≤ ζ * ζ * τ := mul_le_mul this hsτ hs.le (by positivity)
    calc big 64 (ζ * ζ * τ / 64) ≤ big 64 (s ^ 3 / 64) :=
          big_le_big (by norm_num) le_rfl (by positivity)
            (div_le_div_of_nonneg_right hs3' (by norm_num))
            (by rw [div_le_one (by norm_num)]; nlinarith [mul_pos hζ hζ])
      _ ≤ big 256 s := by
          unfold big
          apply Real.exp_le_exp.mpr
          push_cast
          have e : (64 : ℝ) / (s ^ 3 / 64) = 4096 / s ^ 3 := by field_simp; norm_num
          rw [e]
          have hb3 : 1 ≤ 4096 / s ^ 3 := by
            rw [le_div_iff₀ hs3]; nlinarith [pow_le_one₀ hs.le (by linarith : s ≤ 1) (n := 3)]
          have h1 : 4096 / s ^ 3 ≤ (256 / s) ^ 3 := by
            rw [div_pow, div_le_div_iff₀ hs3 hs3]; norm_num; linarith
          calc (4096 / s ^ 3) ^ 64 ≤ ((256 / s) ^ 3) ^ 64 := pow_le_pow_left₀ (by linarith) h1 64
            _ = (256 / s) ^ 192 := by rw [← pow_mul]
            _ ≤ (256 / s) ^ 256 := pow_le_pow_right₀ hb1 (by norm_num)
  have hlc := hrec.largeCongruences hζ hζn
  -- pair choice
  apply pair_choice (R := R) (α := ζ) (D := ζ * n / 16) (by linarith) hloss
  intro T hT hTc x y hxy
  have hF := (fans_explicit_64.{u} τ ζ ζ hζ hζ1 hζ hζ1 hσ0 hσ1 n hfan_big ι A T
    hrec.connected hrec.sync hlc hTc (hprot.restrict hT)).2 x y hxy
  have hlen : ⌊(n : ℝ) ^ (1 + τ)⌋₊ ≤ powerBudget n (1 + σ) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1' (by linarith))
  refine ⟨_, ?_, Fan.longer hF hlen⟩
  have h1 : 1 < (n : ℝ) ^ ((ζ * ζ * τ / ((64 : ℕ) : ℝ)) ^ 64) := by
    have hn1 : 1 < (n : ℝ) := by
      have : (4 / ζ) < n := by
        have hsn : (n : ℝ) ^ s ≤ n := by
          simpa using Real.rpow_le_rpow_of_exponent_le hn1' (by linarith : s ≤ 1)
        linarith
      have : 4 ≤ 4 / ζ := by rw [le_div_iff₀ hζ]; linarith
      linarith
    exact Real.one_lt_rpow hn1 (by positivity)
  show 1 < Fan.size n _
  unfold Fan.size
  exact Nat.lt_ceil.mpr (by exact_mod_cast h1)

end Cerny.Effective.B
