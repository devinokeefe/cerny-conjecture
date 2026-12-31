module

public import Cerny.Main
public import Cerny.Effective.C1.Big
public import Cerny.Effective.C1.First

/-!
# The last window, chosen after a parameter

At one size. The pigeonhole of `last_window` runs near `3` with
ratio `c = 1/8` and starting gap `g`. It gives `b ≤ g` and fine flatness on
`[q₀, q₁] = [3 - 3b/4, 3 - b/16]`. The interior price is `n^{1-(3-d)}` with `d = b/8`.

* `last_core`: the window and every price-`n^{1-(3-d)}` minimizer `w`, with explicit size
  conditions. The window has `3 - q₁ ≤ (q₁ - q₀)/8` and `3 - q₀ ≤ 3g/4`; `w` has density within
  `tol` of the window value `z`, length at most `n^{3-3d}` and `n^{d-2} |w| ≤ τ n / 2`.
* `last_ratio`: the integer ratio. A word with density near the level `x` of a flat first window
  and a word with density near `z` have rank ratio within `1/10` of an integer `1 ≤ k ≤ 2/ζ`
  (through `ratio_windows`).
* `last_window_raw`: `last_window_at` with `K = 640` and `e = 2d`, for a
  first window given by its data `p₀, p₁, x` of width at least `g`.

The flatness statements use `A.rankR (powerBudget n h) / n`, which is `prof A h` by definition.
-/

@[expose] public section

namespace Cerny.Effective.C1

open Cerny

universe u

variable {ι : Type u} {n : ℕ}

/-- `n^{-β} ≤ τ` when `1/τ ≤ n^β`. -/
theorem rpow_neg_le_of {β τ : ℝ} (hn0 : (0 : ℝ) < n) (hτ : 0 < τ)
    (h : 1 / τ ≤ (n : ℝ) ^ β) : (n : ℝ) ^ (-β) ≤ τ := by
  rw [Real.rpow_neg hn0.le, ← one_div]
  exact (one_div_le hτ (by positivity : (0 : ℝ) < (n : ℝ) ^ β)).mp h

/-- The last window with its interior price, at explicit size conditions. The scale is
`β = (1/32)^{128 L} g`. -/
theorem last_core (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hn : 2 ≤ n) {ζ g tol τ : ℝ} {L : ℕ} (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) (hL : 1 < 2 ^ L * ζ)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold) (hg : 0 < g) (hg4 : g ≤ 1 / 4)
    (htol : 0 < tol) (htolζ : tol ≤ ζ / 64) (hτ : 0 < τ)
    (hlog : 4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ ((1 / 32 : ℝ) ^ (128 * L) * g))
    (hpow : 4 / tol ≤ (n : ℝ) ^ ((1 / 32 : ℝ) ^ (128 * L) * g))
    (hln : 18 * Real.log n ≤ (n : ℝ) ^ ((1 / 32 : ℝ) ^ (128 * L) * g))
    (hτn : 2 / τ ≤ (n : ℝ) ^ ((1 / 32 : ℝ) ^ (128 * L) * g)) :
    ∃ q₀ q₁ z d : ℝ, 3 - 3 * g / 4 ≤ q₀ ∧ q₀ < q₁ ∧ q₁ < 3 ∧ 3 - q₁ ≤ (q₁ - q₀) / 8 ∧
      (1 / 32 : ℝ) ^ (128 * L) * g ≤ q₁ - q₀ ∧
      (∀ h, q₀ ≤ h → h ≤ q₁ → |A.rankR (powerBudget n h) / n - z| ≤ tol) ∧
      ζ ≤ z ∧ ζ * n ≤ A.rankR (powerBudget n q₁) ∧
      (1 / 32 : ℝ) ^ (128 * L) * g ≤ d ∧ d ≤ g / 8 ∧ q₀ < 3 - d ∧ 3 - d < q₁ ∧
      ∀ w : List ι, A.PriceMinimizer ((n : ℝ) ^ (1 - (3 - d))) w →
        |(A.rank w : ℝ) / n - z| ≤ tol ∧ (w.length : ℝ) ≤ (n : ℝ) ^ (3 - 3 * d) ∧
        (n : ℝ) ^ (1 - (3 - d)) * w.length ≤ τ * n / 2 := by
  set β := (1 / 32 : ℝ) ^ (128 * L) * g with hβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hβ0 : 0 < β := by positivity
  have htol1 : tol ≤ 1 / 256 := by linarith
  have hmono : ∀ {a b : ℝ}, a ≤ b → (n : ℝ) ^ a ≤ (n : ℝ) ^ b :=
    fun h => Real.rpow_le_rpow_of_exponent_le hn1 h
  have h4tol : (1024 : ℝ) ≤ 4 / tol := by rw [le_div_iff₀ htol]; linarith
  have hfl : 2 / ζ ≤ (n : ℝ) ^ β := by
    refine le_trans ?_ hpow
    rw [div_le_div_iff₀ hζ htol]; linarith
  have e32 : (1 / 8 : ℝ) / 4 = 1 / 32 := by norm_num
  obtain ⟨b, hbβ, hbg, hfine⟩ := last_window A hc hs hn (c := 1 / 8) (w₀ := g) hζ hL ht
    (by norm_num) (by norm_num) hg hg4 (by rw [e32]; exact hlog) (by rw [e32]; exact hfl)
  rw [e32] at hbβ
  have hb32 : 32 * β ≤ b := by
    have : 4 * β / (1 / 8) = 32 * β := by ring
    linarith
  have hb0 : 0 < b := by linarith
  set q₀ := 3 - 3 * b / 4 with hq₀
  set q₁ := 3 - b / 16 with hq₁
  set e := b / 8 with he
  -- fine flatness at density `tol / 2`
  have hfine' : ∀ h h' : ℝ, q₀ ≤ h → h ≤ h' → h' ≤ q₁ →
      A.rankR (powerBudget n h) - A.rankR (powerBudget n h') ≤ tol / 2 * n := by
    intro h h' hh hhh hh'
    have hf := hfine h h' hh hhh (by rw [hq₁] at hh'; linarith)
    have hκ : β ≤ 1 / 8 * b / 4 := by linarith
    have hp : 2 / (tol / 2) ≤ (n : ℝ) ^ (1 / 8 * b / 4) := by
      rw [show 2 / (tol / 2) = 4 / tol by field_simp; ring]
      exact hpow.trans (hmono hκ)
    have htk := tol_of_pow (κ := 1 / 8 * b / 4) (by linarith) (by positivity)
      (show 1 ≤ n by omega) hp
    rw [div_le_iff₀ hn0] at htk
    linarith
  set z := A.rankR (powerBudget n q₀) / n with hz
  have hflat : ∀ h, q₀ ≤ h → h ≤ q₁ → |A.rankR (powerBudget n h) / n - z| ≤ tol / 2 := by
    intro h hh hh'
    have h1 := hfine' q₀ h le_rfl hh hh'
    have h2 : A.rankR (powerBudget n h) ≤ A.rankR (powerBudget n q₀) :=
      A.rankR_antitone (powerBudget_mono hn1 hh)
    rw [hz, abs_sub_comm, abs_of_nonneg (by rw [← sub_div]; exact div_nonneg (by linarith) hn0.le),
      ← sub_div, div_le_iff₀ hn0]
    linarith
  have hfloor : ζ * n ≤ A.rankR (powerBudget n q₁) :=
    rank_floor_pow A hs ht (budget_of_pow hζ (show 1 ≤ n by omega) (by rw [hq₁]; linarith) hfl)
  have hq01 : q₀ ≤ q₁ := by rw [hq₀, hq₁]; linarith
  have hzq : A.rankR (powerBudget n q₁) / n ≤ z :=
    div_le_div_of_nonneg_right (A.rankR_antitone (powerBudget_mono hn1 hq01)) hn0.le
  have hζz : ζ ≤ z := by
    have : ζ ≤ A.rankR (powerBudget n q₁) / n := by rw [le_div_iff₀ hn0]; linarith
    linarith
  refine ⟨q₀, q₁, z, e, by rw [hq₀]; linarith, by rw [hq₀, hq₁]; linarith,
    by rw [hq₁]; linarith, by rw [hq₀, hq₁]; linarith, by rw [hq₀, hq₁]; linarith,
    fun h hh hh' => (hflat h hh hh').trans (by linarith), hζz, hfloor,
    by rw [he]; linarith, by rw [he]; linarith, by rw [hq₀, he]; linarith,
    by rw [hq₁, he]; linarith, ?_⟩
  intro w hw
  -- Corollary 3.6 (ii) at `Q = 3 - e/2` on `[q₀, q₁]`
  have hd40 : 40 ≤ (n : ℝ) ^ (q₁ - (3 - e)) :=
    (by linarith : (40 : ℝ) ≤ 4 / tol).trans (hpow.trans (hmono (by rw [hq₁, he]; linarith)))
  have hd1 : 1 ≤ q₁ := by rw [hq₁]; linarith
  obtain ⟨hlo, hhi⟩ := hw.interior_rank (a := q₀) hn2 hd1 hd40
  have herr : 1 / (n : ℝ) ^ (3 - e - q₀) ≤ tol / 2 := by
    have h1 : 2 / tol ≤ (n : ℝ) ^ (3 - e - q₀) := by
      refine le_trans ?_ (hpow.trans (hmono (by rw [hq₀, he]; linarith)))
      exact div_le_div_of_nonneg_right (by norm_num) htol.le
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ htol] at h1
    linarith
  have hrank : |(A.rank w : ℝ) / n - z| ≤ tol := by
    have h1 := hflat q₁ hq01 le_rfl
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1]
  have hsmall : 64 * (A.rankR (powerBudget n q₀) - A.rankR (powerBudget n q₁)) ≤
      A.rankR (powerBudget n q₁) / 2 := by
    have h1 := hfine' q₀ q₁ le_rfl hq01 le_rfl
    have : tol * n ≤ ζ / 64 * n := mul_le_mul_of_nonneg_right htolζ hn0.le
    linarith
  have hlen := hw.interior_length hc hn2 (a := q₀) (d := q₁) (by rw [hq₀]; linarith) hq01
    (by rw [he]; linarith) hd40 hsmall
  have hlog2 : 9 * (Real.log n / Real.log 2) ≤ (n : ℝ) ^ β := by
    have := log2_le hn1
    linarith
  have hlen' : (w.length : ℝ) ≤ (n : ℝ) ^ (β + q₀) := by
    rw [Real.rpow_add hn0]
    exact hlen.trans (mul_le_mul_of_nonneg_right hlog2 (by positivity))
  refine ⟨hrank, hlen'.trans (hmono (by rw [hq₀, he]; linarith)), ?_⟩
  have hτ2 : 1 / (τ / 2) ≤ (n : ℝ) ^ β := by rw [one_div_div]; exact hτn
  have hp0 : 0 ≤ (n : ℝ) ^ (1 - (3 - e)) := by positivity
  calc (n : ℝ) ^ (1 - (3 - e)) * w.length ≤
        (n : ℝ) ^ (1 - (3 - e)) * (n : ℝ) ^ (β + q₀) :=
        mul_le_mul_of_nonneg_left hlen' hp0
    _ = (n : ℝ) ^ (1 - (3 - e) + (β + q₀)) := (Real.rpow_add hn0 _ _).symm
    _ ≤ (n : ℝ) ^ (1 + -β) := hmono (by rw [hq₀, he]; linarith)
    _ = n * (n : ℝ) ^ (-β) := by rw [Real.rpow_add hn0, Real.rpow_one]
    _ ≤ n * (τ / 2) := mul_le_mul_of_nonneg_left (rpow_neg_le_of hn0 (by positivity) hτ2) hn0.le
    _ = τ * n / 2 := by ring

/-- The ratio of two densities near `x` and `z` is near the ratio of the levels. -/
theorem ratio_near {X X₀ Z Z₀ ζ ε : ℝ} (hζ : 0 < ζ) (hX₀ : 0 ≤ X₀) (hX₀1 : X₀ ≤ 1)
    (hZ₀ : ζ ≤ Z₀) (hZ₀1 : Z₀ ≤ 1) (hZ : ζ / 2 ≤ Z) (hX : |X - X₀| ≤ ε) (hZε : |Z - Z₀| ≤ ε) :
    |X / Z - X₀ / Z₀| ≤ 4 * ε / ζ ^ 2 := by
  have hZ0 : 0 < Z := by linarith
  have hZ₀0 : 0 < Z₀ := by linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans hX
  rw [div_sub_div _ _ hZ0.ne' hZ₀0.ne', abs_div, abs_of_pos (mul_pos hZ0 hZ₀0),
    div_le_div_iff₀ (mul_pos hZ0 hZ₀0) (by positivity)]
  have e1 : X * Z₀ - Z * X₀ = (X - X₀) * Z₀ + X₀ * (Z₀ - Z) := by ring
  have h1 : |X * Z₀ - Z * X₀| ≤ 2 * ε := by
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hZ₀0, abs_of_nonneg hX₀, abs_sub_comm Z₀]
    nlinarith [abs_nonneg (X - X₀), abs_nonneg (Z - Z₀)]
  have h2 : ζ ^ 2 / 2 ≤ Z * Z₀ := by nlinarith
  nlinarith

/-- The integer ratio of the count step (between a flat first window and the
last window): a word `B` with density near `x` and a word `w` with density near `z` have
`||QB|/|Qw| - k| ≤ 1/10` for an integer `1 ≤ k ≤ 2/ζ`. -/
theorem last_ratio (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hn : 2 ≤ n)
    {ζ tol s p₀ p₁ q₀ q₁ x z : ℝ} (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) (htol : 0 < tol)
    (htolζ : tol ≤ ζ ^ 3 / 4096) (hs : 0 ≤ s) (hp₀ : 2 ≤ p₀) (hsp : s ≤ p₁ - p₀)
    (hpq : p₁ ≤ q₀) (hsq : s ≤ q₁ - q₀) (hJ : 8 / tol ≤ (n : ℝ) ^ s)
    (hfp : ∀ h, p₀ ≤ h → h ≤ p₁ → |A.rankR (powerBudget n h) / n - x| ≤ tol)
    (hfq : ∀ h, q₀ ≤ h → h ≤ q₁ → |A.rankR (powerBudget n h) / n - z| ≤ tol)
    (hz : ζ * n ≤ A.rankR (powerBudget n q₁)) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ 2 / ζ ∧ ∀ B w : List ι, |(A.rank B : ℝ) / n - x| ≤ tol →
      |(A.rank w : ℝ) / n - z| ≤ tol → |((A.fullImage B).card : ℝ) / A.rank w - k| ≤ 1 / 10 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hζ1 : ζ ≤ 1 := by linarith
  have hζ3 : ζ ^ 3 ≤ ζ := by
    have : ζ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have htol1 : tol ≤ 1 / 4096 := by
    have : ζ ^ 3 ≤ 1 := pow_le_one₀ hζ.le hζ1
    linarith
  -- flatness of both windows at `η = 2 tol` in ranks
  have hpp : p₀ ≤ p₁ := by linarith
  have hqq : q₀ ≤ q₁ := by linarith
  have hfp' : A.rankR (powerBudget n p₀) - A.rankR (powerBudget n p₁) ≤ 2 * tol * n := by
    have h1 := (abs_le.mp (hfp p₀ le_rfl hpp)).2
    have h2 := (abs_le.mp (hfp p₁ hpp le_rfl)).1
    have : (A.rankR (powerBudget n p₀) - A.rankR (powerBudget n p₁)) / n ≤ 2 * tol := by
      rw [sub_div]; linarith
    rwa [div_le_iff₀ hn0] at this
  have hfq' : A.rankR (powerBudget n q₀) - A.rankR (powerBudget n q₁) ≤ 2 * tol * n := by
    have h1 := (abs_le.mp (hfq q₀ le_rfl hqq)).2
    have h2 := (abs_le.mp (hfq q₁ hqq le_rfl)).1
    have : (A.rankR (powerBudget n q₀) - A.rankR (powerBudget n q₁)) / n ≤ 2 * tol := by
      rw [sub_div]; linarith
    rwa [div_le_iff₀ hn0] at this
  have hJ' : (4 + ⌈4 / (2 * tol)⌉₊ : ℝ) ≤ (n : ℝ) ^ s := by
    have h1 : (⌈4 / (2 * tol)⌉₊ : ℝ) ≤ 4 / (2 * tol) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 4 / (2 * tol) = 2 / tol := by field_simp; ring
    have h3 : 5 + 2 / tol ≤ 8 / tol := by
      rw [show 8 / tol = 2 / tol + 6 / tol by ring]
      have : 5 ≤ 6 / tol := by rw [le_div_iff₀ htol]; linarith
      linarith
    linarith
  obtain ⟨k, hk1, hkb⟩ := ratio_windows A hc hn hζ hζ4 (η := 2 * tol) (by positivity) hs hp₀
    hpq hsp hsq hJ' hfp' hfq' hz
  have h136 : 136 * (2 * tol) / ζ ^ 3 ≤ 1 / 15 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  -- the levels and the two densities
  set X₀ := A.rankR (powerBudget n p₀) / n with hX₀
  set Z₀ := A.rankR (powerBudget n q₀) / n with hZ₀
  have hX₀0 : 0 ≤ X₀ := div_nonneg (A.rankR_pos _).le hn0.le
  have hX₀1 : X₀ ≤ 1 := by
    rw [hX₀, div_le_one hn0]; simpa using A.rankR_le_card (powerBudget n p₀)
  have hZ₀1 : Z₀ ≤ 1 := by
    rw [hZ₀, div_le_one hn0]; simpa using A.rankR_le_card (powerBudget n q₀)
  have hZ₀ζ : ζ ≤ Z₀ := by
    rw [hZ₀, le_div_iff₀ hn0]
    exact hz.trans (A.rankR_antitone (powerBudget_mono hn1 hqq))
  have hrat : A.rankR (powerBudget n p₀) / A.rankR (powerBudget n q₀) = X₀ / Z₀ := by
    rw [hX₀, hZ₀]; field_simp
  rw [hrat] at hkb
  refine ⟨k, hk1, ?_, fun B w hB hw => ?_⟩
  · have h1 := (abs_le.mp hkb).1
    have h2 : X₀ / Z₀ ≤ 1 / ζ := by
      rw [div_le_div_iff₀ (by linarith) hζ]; nlinarith
    have h3 : 1 / ζ + 1 ≤ 2 / ζ := by
      rw [show 2 / ζ = 1 / ζ + 1 / ζ by ring]
      have : 1 ≤ 1 / ζ := by rw [le_div_iff₀ hζ]; linarith
      linarith
    linarith
  have hXB : |(A.rank B : ℝ) / n - X₀| ≤ 2 * tol := by
    have h1 := hfp p₀ le_rfl hpp
    rw [← hX₀] at h1
    calc |(A.rank B : ℝ) / n - X₀| = |((A.rank B : ℝ) / n - x) - (X₀ - x)| := by ring_nf
      _ ≤ |(A.rank B : ℝ) / n - x| + |X₀ - x| := abs_sub _ _
      _ ≤ 2 * tol := by linarith
  have hZw : |(A.rank w : ℝ) / n - Z₀| ≤ 2 * tol := by
    have h1 := hfq q₀ le_rfl hqq
    rw [← hZ₀] at h1
    calc |(A.rank w : ℝ) / n - Z₀| = |((A.rank w : ℝ) / n - z) - (Z₀ - z)| := by ring_nf
      _ ≤ |(A.rank w : ℝ) / n - z| + |Z₀ - z| := abs_sub _ _
      _ ≤ 2 * tol := by linarith
  have hZw2 : ζ / 2 ≤ (A.rank w : ℝ) / n := by
    have := (abs_le.mp hZw).1
    have : 2 * tol ≤ ζ / 2 := by linarith
    linarith
  have hnear := ratio_near hζ hX₀0 hX₀1 hZ₀ζ hZ₀1 hZw2 hXB hZw
  have hnear' : 4 * (2 * tol) / ζ ^ 2 ≤ 1 / 30 := by
    rw [div_le_iff₀ (by positivity)]
    have : ζ ^ 3 ≤ ζ ^ 2 := by nlinarith
    linarith
  have hBw : ((A.fullImage B).card : ℝ) / A.rank w = (A.rank B : ℝ) / n / ((A.rank w : ℝ) / n) := by
    rw [div_div_div_cancel_right₀ hn0.ne']; rfl
  rw [hBw]
  calc |(A.rank B : ℝ) / n / ((A.rank w : ℝ) / n) - k|
      = |((A.rank B : ℝ) / n / ((A.rank w : ℝ) / n) - X₀ / Z₀) + (X₀ / Z₀ - k)| := by ring_nf
    _ ≤ |(A.rank B : ℝ) / n / ((A.rank w : ℝ) / n) - X₀ / Z₀| + |X₀ / Z₀ - k| :=
        abs_add_le _ _
    _ ≤ 1 / 10 := by linarith

/-- The pigeonhole ratio at `L = levels ζ` is at least `(ζ/640)^640`. -/
theorem levels_scale {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    (ζ / 640) ^ 640 ≤ (1 / 32 : ℝ) ^ (128 * (Nat.log 2 ⌊1 / ζ⌋₊ + 1)) := by
  set L := Nat.log 2 ⌊1 / ζ⌋₊ + 1 with hL
  have hζ' : 1 ≤ 1 / ζ := by rw [le_div_iff₀ hζ]; linarith
  have hm : ⌊1 / ζ⌋₊ ≠ 0 := Nat.one_le_iff_ne_zero.mp ((Nat.one_le_floor_iff _).mpr hζ')
  have h1 : ((2 ^ Nat.log 2 ⌊1 / ζ⌋₊ : ℕ) : ℝ) ≤ ⌊1 / ζ⌋₊ := by
    exact_mod_cast Nat.pow_log_le_self 2 hm
  have h3 : (⌊1 / ζ⌋₊ : ℝ) ≤ 1 / ζ := Nat.floor_le (by positivity)
  have h2 : (2 : ℝ) ^ L ≤ 2 / ζ := by
    rw [hL, pow_succ, show 2 / ζ = 1 / ζ * 2 by ring]
    push_cast at h1
    linarith
  have h4 : ζ / 2 ≤ (1 / 2 : ℝ) ^ L := by
    rw [one_div_pow, le_div_iff₀ (by positivity)]
    calc ζ / 2 * 2 ^ L ≤ ζ / 2 * (2 / ζ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 := by field_simp
  have h5 : (1 / 32 : ℝ) ^ (128 * L) = ((1 / 2 : ℝ) ^ L) ^ 640 := by
    rw [show (1 / 32 : ℝ) = (1 / 2) ^ 5 by norm_num, ← pow_mul, ← pow_mul,
      show 5 * (128 * L) = L * 640 by ring]
  rw [h5]
  exact pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_left hζ.le (by norm_num)
    (by norm_num)).trans h4) 640

/-- `last_window_at` with `K = 640`, for a first
window `[p₀, p₁]` with level `x` and width at least `g`: a last window `[q₀, q₁]` flat within
`tol`, within `g` of `3`, of width at least `(ζ/640)^640 g`; a price minimizer `w` at exponent
`3 - e/2`, `(ζ/640)^640 g ≤ e ≤ g`, with `|w| ≤ n^{3-e}` and `n^{e/2-2} |w| ≤ τ n`; and an
integer `1 ≤ k ≤ 2/ζ` with `||QB|/|Qw| - k| ≤ 1/10` for every word `B` of density near `x`. -/
theorem last_window_raw (ζ tol g τ : ℝ) (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) (htol : 0 < tol)
    (htolK : tol ≤ (ζ / 640) ^ 640) (hg : 0 < g) (hgK : g ≤ (ζ / 640) ^ 640) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (n : ℕ) (hn : big 640 (tol * g) ≤ n)
    (hlogτ : (640 / g) ^ 640 * Real.log (2 / τ) ≤ Real.log n)
    (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold) (p₀ p₁ x : ℝ) (hp₀ : 2 ≤ p₀)
    (hgp : g ≤ p₁ - p₀) (hp₁ : p₁ ≤ 3)
    (hfp : ∀ h, p₀ ≤ h → h ≤ p₁ → |A.rankR (powerBudget n h) / n - x| ≤ tol) :
    ∃ (q₀ q₁ z e : ℝ) (k : ℕ) (w : List ι),
      3 - g ≤ q₀ ∧ q₀ < q₁ ∧ q₁ < 3 ∧ 3 - q₁ ≤ (q₁ - q₀) / 8 ∧
      (ζ / 640) ^ 640 * g ≤ q₁ - q₀ ∧
      (∀ h, q₀ ≤ h → h ≤ q₁ → |A.rankR (powerBudget n h) / n - z| ≤ tol) ∧
      (ζ / 640) ^ 640 * g ≤ e ∧ e ≤ g ∧
      A.PriceMinimizer ((n : ℝ) ^ (1 - (3 - e / 2))) w ∧
      1 ≤ k ∧ (k : ℝ) ≤ 2 / ζ ∧
      (∀ B : List ι, |(A.rank B : ℝ) / n - x| ≤ tol →
        |((A.fullImage B).card : ℝ) / A.rank w - k| ≤ 1 / 10) ∧
      (w.length : ℝ) ≤ (n : ℝ) ^ (3 - e) ∧
      (n : ℝ) ^ (1 - (3 - e / 2)) * w.length ≤ τ * n := by
  set L := Nat.log 2 ⌊1 / ζ⌋₊ + 1 with hL
  have hζ1 : ζ ≤ 1 := by linarith
  have hζ640 : ζ / 640 ≤ 1 := by linarith
  set a := (ζ / 640) ^ 640 with ha
  have ha0 : 0 < a := by positivity
  have haζ : a ≤ ζ / 640 := pow_le_of_le_one (by positivity) hζ640 (by norm_num)
  have ha3 : a ≤ ζ ^ 3 / 4096 := by
    have h1 : a ≤ (ζ / 640) ^ 3 := pow_le_pow_of_le_one (by positivity) hζ640 (by norm_num)
    have h2 : (ζ / 640) ^ 3 ≤ ζ ^ 3 / 4096 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    exact h1.trans h2
  have haL : a ≤ (1 / 32 : ℝ) ^ (128 * L) := levels_scale hζ hζ1
  clear_value a
  clear ha
  set β := (1 / 32 : ℝ) ^ (128 * L) * g with hβ
  set β' := a * g with hβ'
  have ha4 : a ≤ 1 / 4 := by linarith
  have hag : g ≤ a := hgK
  have hg4 : g ≤ 1 / 4 := by linarith
  have htol64 : tol ≤ ζ / 64 := by linarith
  have htol3 : tol ≤ ζ ^ 3 / 4096 := by linarith
  have htol1 : tol ≤ 1 := by linarith
  have hβ'β : β' ≤ β := mul_le_mul_of_nonneg_right haL hg.le
  have hβ'0 : 0 < β' := by positivity
  have hβ'1 : β' ≤ 1 := by nlinarith
  have hβ'g : β' ≤ g / 4 := by nlinarith
  have hβ'g2 : g * g ≤ β' := mul_le_mul_of_nonneg_right hag hg.le
  -- the threshold
  set σ := tol * g with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := by nlinarith
  have hx : big 2 (σ ^ 2 / (18 : ℕ)) ≤ n :=
    (big_two_le (m := 2) (C := 18) (by norm_num) (by norm_num) hσ0 hσ1 le_rfl).trans
      ((big_mono_K (by norm_num) (by norm_num) hσ0 hσ1).trans hn)
  have hx0 : 0 < σ ^ 2 / ((18 : ℕ) : ℝ) := by positivity
  have hσβ : σ ^ 2 / ((18 : ℕ) : ℝ) ≤ tol * β' / 8 := by
    push_cast
    have : σ ^ 2 ≤ tol * β' := by
      rw [hσ, mul_pow]
      exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) htol.le
    have : 0 ≤ tol * β' := by positivity
    linarith
  have hb : ∀ y : ℝ, tol * β' / 8 ≤ y → y ≤ 1 → big 2 y ≤ n := fun y hy hy1 =>
    (big_le_big (K := 2) (K' := 2) (by norm_num) le_rfl hx0 (hσβ.trans hy) hy1).trans hx
  have hτβ : tol * β' ≤ β' / 256 := by
    have := mul_le_mul_of_nonneg_right (show tol ≤ 1 / 256 by linarith) hβ'0.le
    linarith
  have hτβ0 : 0 ≤ tol * β' := by positivity
  have h16 : big 2 (β' / 16) ≤ n := hb _ (by linarith) (by linarith)
  have h18 : big 2 (β' / 18) ≤ n := hb _ (by linarith) (by linarith)
  have h4 : big 2 (β' / (4 / tol)) ≤ n := by
    rw [div_div_eq_mul_div, mul_comm]
    exact hb _ (by linarith) (by linarith)
  have h8 : big 2 (β' / (8 / tol)) ≤ n := by
    rw [div_div_eq_mul_div, mul_comm]
    exact hb _ (by linarith) (by linarith)
  have hn3 := three_le_of_big (by positivity) (by linarith) h16
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hmono : ∀ {a b : ℝ}, a ≤ b → (n : ℝ) ^ a ≤ (n : ℝ) ^ b :=
    fun h => Real.rpow_le_rpow_of_exponent_le hn1 h
  have hpow := le_rpow_of_big (K := 2) le_rfl hβ'0 hβ'1 (L := 4 / tol)
    (by rw [le_div_iff₀ htol]; linarith) h4
  have hJ := le_rpow_of_big (K := 2) le_rfl hβ'0 hβ'1 (L := 8 / tol)
    (by rw [le_div_iff₀ htol]; linarith) h8
  have hln := (log_lt_rpow_of_big (K := 2) le_rfl hβ'0 hβ'1 (M := 18) (by norm_num) h18).le
  -- `2/τ ≤ n^{β'}` from the logarithmic condition
  have hτn : 2 / τ ≤ (n : ℝ) ^ β' := by
    have hl0 : 0 ≤ Real.log (2 / τ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hτ]; linarith)
    have hg640 : 1 ≤ 640 / g := by rw [le_div_iff₀ hg]; linarith
    have hK : 1 ≤ β' * (640 / g) ^ 640 := by
      have h1 : (640 / g) ^ 2 ≤ (640 / g) ^ 640 := pow_le_pow_right₀ hg640 (by norm_num)
      have h2 : g * g * (640 / g) ^ 2 = 640 ^ 2 := by field_simp
      calc (1 : ℝ) ≤ g * g * (640 / g) ^ 2 := by rw [h2]; norm_num
        _ ≤ β' * (640 / g) ^ 2 := mul_le_mul_of_nonneg_right hβ'g2 (by positivity)
        _ ≤ β' * (640 / g) ^ 640 := mul_le_mul_of_nonneg_left h1 hβ'0.le
    have hlog : Real.log (2 / τ) ≤ β' * Real.log n := by
      calc Real.log (2 / τ) ≤ β' * (640 / g) ^ 640 * Real.log (2 / τ) :=
            le_mul_of_one_le_left hl0 hK
        _ = β' * ((640 / g) ^ 640 * Real.log (2 / τ)) := mul_assoc _ _ _
        _ ≤ β' * Real.log n := mul_le_mul_of_nonneg_left hlogτ hβ'0.le
    calc 2 / τ = Real.exp (Real.log (2 / τ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (β' * Real.log n) := Real.exp_le_exp.mpr hlog
      _ = (n : ℝ) ^ β' := by rw [Real.rpow_def_of_pos hn0, mul_comm]
  obtain ⟨q₀, q₁, z, d, hq0, hq01, hq1, hfin, hwid, hflat, -, hfloor, hd0, hd8, -, -, hmin⟩ :=
    last_core A hc hs (by omega) hζ hζ4 (two_pow_levels hζ) ht hg hg4 htol htol64 hτ
      ((clog_le_rpow hβ'0 hβ'1 h16).trans (hmono hβ'β)) (hpow.trans (hmono hβ'β))
      (hln.trans (hmono hβ'β)) (hτn.trans (hmono hβ'β))
  obtain ⟨k, hk1, hk2, hk⟩ := last_ratio A hc (by omega) hζ hζ4 htol htol3 (p₁ := p₀ + β')
    hβ'0.le hp₀ (by linarith) (by linarith) (by linarith) hJ
    (fun h hh hh' => hfp h hh (by linarith)) hflat hfloor
  obtain ⟨w, hw⟩ := A.exists_priceMinimizer (p := (n : ℝ) ^ (1 - (3 - d))) (by positivity)
  obtain ⟨hwr, hwl, hwp⟩ := hmin w hw
  have hd2 : 2 * d / 2 = d := by ring
  have hτn0 : 0 ≤ τ * n := by positivity
  refine ⟨q₀, q₁, z, 2 * d, k, w, by linarith only [hq0, hg], hq01, hq1, hfin,
    hβ'β.trans hwid, hflat, by linarith only [hβ'β, hd0, hβ'0], by linarith only [hd8, hg],
    by rw [hd2]; exact hw, hk1, hk2, fun B hB => hk B w hB hwr,
    hwl.trans (hmono (by linarith only [hβ'β, hd0, hβ'0])), by rw [hd2]; linarith only [hwp, hτn0]⟩

end Cerny.Effective.C1
