module

public import Cerny.Main
public import Cerny.Effective.Interfaces
public import Cerny.Effective.C2.ChartGauge
public import Cerny.Effective.C2.SmallGauge
public import Cerny.Effective.C2.CheapOne
public import Cerny.Effective.C2.EarlyLoss

/-!
# One-size statements for `chart_at` and `small_at`

`chart_at'` and `small_at_lin` are phrased with the data that the windows supply at one size
and are proved from `chart_gauge`, `sparse_tests_lin` and `small_gauge`. They take the
constants of the interfaces (`LocalDropExplicit K`, `SparseExplicitLinear K`) as arguments;
`CaseA.lean` takes these from `local_drop_explicit` and `sparse_explicit_linear`.

What the windows must supply at one size:

* `chart_at'`: a coarse window `[n^{2+h/4}, n^{p-ε₀/4}]` with `h ≤ ρ_drop = (expo K ζ)^2`,
  that is, a first window that starts within `ρ_drop/4` of `2`.
* `small_at_lin`: the chart of `chart_at'`; a terminal word with price `P/n^2`, `P ≤ 8/ζ`, and
  density at least `ζ`; and, for the gap `e` that the statement constrains, a price-`n^{-2+e/2}`
  minimizer `w` (the last window at `ℓ = 3 - e/2`) whose rank ratio to the chart is within
  `1/10` of an integer `1 ≤ k ≤ 2/s`, with `|w| ≤ n^{3-e}`. The caller chooses
  `e = min(δ/24, ρ/8)` with `δ = diffuseMargin (2 + 2(p-2)/3) p (sparseXiLin K ζ p)`, then
  `ε₀ ≤ e`, then `h ≤ ε₀/4`, then the windows. The chart offset `h/4` is thus at most `e/16`;
  it is linear in `p - 2` because the sparse exponent `sparseXiLin K ζ p` is.

The fields of the chart that the consumers use are the word `q.B`, its density
`ζ n ≤ rank q.B`, its length (`q.B.length ≤ q.H = ⌊n^{2+h}⌋`, from `Good.duration`), and the
fine density of `q.B`, which the caller gets from the fine flatness of the window on
`[n^{2+h/4}, n^{2+h}]`, since `rank q.B = minRank T` with `q.s 0 ≤ T ≤ q.H`
(`Good.select`). The time inequalities are not needed: case (G) reads them off the band at
`2 + e` (`high_branch_at`).

Uniformity: `high_branch_at` uses the loss exponent `a_L = log_n d(2+e)` itself, not a
rounded exponent `α̂`; `amp_lower` bounds every margin of the amplification below by
`e(p-2)/9728`, uniformly for `a_L` in `[ρ + e/2, 3 + 3e/2 - p]`, so no threshold depends on
`a_L`.
-/

@[expose] public section

namespace Cerny.Effective.C2

open Cerny Cerny.Effective Cerny.Effective.Scale Cerny.Effective.High Cerny.Effective.Diffuse Real

universe u

/-- One-size `chart_at`: the first chart at one size (Prop 10.1). -/
theorem chart_at' {K : ℕ} (hK1 : 1 ≤ K) (hK : LocalDropExplicit.{u} K) :
    ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 / 4 → ∀ p ε₀ h : ℝ,
      0 < h → h ≤ expo K ζ * expo K ζ → h ≤ ε₀ / 4 → 2 + h ≤ p - ε₀ / 4 →
      ∀ n : ℕ, big (K + 96) (h ^ 2) ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          64 * (A.rankR (powerBudget n (2 + h / 4)) - A.rankR (powerBudget n (p - ε₀ / 4))) ≤
            A.rankR (powerBudget n (p - ε₀ / 4)) / 2 →
            ∃ q : Scale.Point ι, ChartOne A q (expo K ζ * expo K ζ) p ε₀ ∧
              ζ * n ≤ A.rank q.B ∧ q.s 0 = powerBudget n (2 + h / 4) ∧
              q.H = powerBudget n (2 + h) := by
  intro ζ hζ hζ4 p ε₀ h hh hhρ hhε hhp n hn ι _ A hrec hrt hcoarse
  have hζ1 : ζ ≤ 1 := by linarith
  have he1 : expo K ζ ≤ 1 := expo_le_one hζ
  have hρ : expo K ζ * expo K ζ ≤ expo K ζ := by
    have := mul_le_mul_of_nonneg_left he1 (expo_pos K ζ).le; rwa [mul_one] at this
  have hhζ : h ≤ ζ := hhρ.trans (hρ.trans (expo_le_self hK1 hζ))
  have hh1 : h ≤ 1 := by linarith
  have hs0 : 0 < h ^ 2 := by positivity
  have hs1 : h ^ 2 ≤ 1 := by nlinarith
  have hsh : h ^ 2 ≤ h := by nlinarith
  -- n^{1-h} ≥ 2/ζ: the rank floor at n^{2+h} and the large congruences
  have hpow : 2 / ζ ≤ (n : ℝ) ^ (1 - h) := by
    refine pow_ge_of_big (K := K + 96) (a := 48) (c := 1) (by omega) (by norm_num) ?_ hs0 hs1
      ?_ ?_ ?_ hn
    · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) K]
    · push_cast; nlinarith
    · rw [le_div_iff₀ hζ]; linarith
    · rw [pow_one, div_le_div_iff₀ hζ hs0]; push_cast; nlinarith
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_exp (by positivity)) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnh : (n : ℝ) ^ (1 - h) ≤ n := by
    calc (n : ℝ) ^ (1 - h) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = n := Real.rpow_one _
  have hζn : 1 ≤ ζ * n := by
    have : 2 / ζ ≤ n := hpow.trans hnh
    rw [div_le_iff₀ hζ] at this; linarith
  have hcong := hrec.largeCongruences hζ hζn
  have hfloor : ζ * n ≤ (A.minRank (powerBudget n (2 + h)) : ℝ) := by
    have hb : 2 * (powerBudget n (2 + h) : ℝ) ≤ ζ * (n : ℝ) ^ 3 := by
      have h1 : (powerBudget n (2 + h) : ℝ) ≤ (n : ℝ) ^ (2 + h) := powerBudget_le _
      have h2 : (n : ℝ) ^ (2 + h) * (n : ℝ) ^ (1 - h) = (n : ℝ) ^ 3 := by
        rw [← Real.rpow_add hn0]; norm_num
      have h3 : 2 * (n : ℝ) ^ (2 + h) ≤ ζ * (n : ℝ) ^ 3 := by
        rw [← h2]
        have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (2 + h))
        rw [div_le_iff₀ hζ] at hpow
        nlinarith [Real.rpow_pos_of_pos hn0 (2 + h)]
      linarith
    exact A.rankR_ge_of_budget hrec.sync hrt hb
  exact chart_gauge hK hK1 hζ hζ1 hζ hζ1 A hrec.connected hrec.sync hcong hh hhρ hhε hhp
    hfloor hcoarse hn

/-- The linear sparse exponent of the terminal word at the count horizon `2 + (p-2)/3`. -/
noncomputable def sparseXiLin (K : ℕ) (ζ p : ℝ) : ℝ := (p - 2) / 3 * (ζ * ζ / K) ^ K

/-- The sparse test law at one size, from `SparseExplicitLinear K`. -/
theorem sparse_tests_lin {K : ℕ} (hK : SparseExplicitLinear.{u} K) {α β η P : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    {n : ℕ} (hn : big K (α * β * η / K) ≤ n) {ι : Type u} [Fintype ι] (A : DFA ι (Fin n))
    (hc : A.StronglyConnected) (hs : A.Synchronizing) (hb : A.LargeCongruences β)
    {w : List ι} (hw : A.PriceMinimizer (P / (n : ℝ) ^ 2) w) (hd : α * n ≤ A.rank w)
    (hP : P ≤ (n : ℝ) ^ (η * (α * β / K) ^ K)) :
    ∃ F : Stat.Draw ι, (∀ j : F.Ω, (F.word j).length ≤ powerBudget n (2 + η)) ∧
      SparseLaw A F.law F.word (powerBudget n (η * (α * β / K) ^ K))
        ((n : ℝ) ^ (-(η * (α * β / K) ^ K))) := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  apply hK η α β hα hα1 hβ hβ1 hη hη1 n hn ι A (A.fullImage w) hc hs hb hd
  intro v
  apply (hw.loss_image v).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Real.rpow_add hn0, Real.rpow_neg hn0.le, Real.rpow_two, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hP (sq_nonneg _) |>.trans_eq (by rw [sq])

/-- One-size `small_at` with the linear sparse law: the margin
`δ = diffuseMargin (2 + 2(p-2)/3) p (sparseXiLin K ζ p)` is linear in `p - 2`, hence so is the
admissible `e = min(δ/24, ρ/8)` and the chart parameter `ε₀ = e`. -/
theorem small_at_lin {K : ℕ} (hK1 : 1 ≤ K) (hS : SparseExplicitLinear.{u} K) :
    ∀ (ζ ρ p ε₀ e s P : ℝ) (k : ℕ), 0 < ζ → ζ ≤ 1 / 4 → 2 < p → p ≤ 3 → 1 ≤ k →
      0 < e → e ≤ diffuseMargin (2 + 2 * (p - 2) / 3) p (sparseXiLin K ζ p) / 24 → e ≤ ρ / 8 →
      ε₀ ≤ e →
      ε₀ ≤ 48 * diffuseMargin (2 + 2 * (p - 2) / 3) p (sparseXiLin K ζ p) →
      ε₀ / 2 ≤ (p - 2) / 3 →
      0 < s → s ≤ highLam e p → s ≤ ε₀ / 4 → s ≤ ζ → (k : ℝ) ≤ 2 / s → P ≤ 8 / ζ →
      ∀ n : ℕ, big (K + 30000) s ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ∀ q : Scale.Point ι, ChartOne A q ρ p ε₀ →
          ζ * n ≤ A.rank q.B →
          ∀ wT : List ι, A.PriceMinimizer (P / (n : ℝ) ^ 2) wT → ζ * n ≤ A.rank wT →
          ∀ w : List ι, A.PriceMinimizer ((n : ℝ) ^ (1 - (3 - e / 2))) w →
            |((A.fullImage q.B).card : ℝ) / A.rank w - k| ≤ 1 / 10 →
            (w.length : ℝ) ≤ (n : ℝ) ^ (3 - e) →
              SmallAt A q.B (2 + (p - 2) / 3)
                (diffuseMargin (2 + 2 * (p - 2) / 3) p (sparseXiLin K ζ p)) := by
  intro ζ ρ p ε₀ e s P k hζ hζ4 hp hp3 hk he heδ heρ hε₀e hε₀d hεa hs0 hsl hsε hsζ hks hP n hn
    ι _ A hrec q c hdense wT hwT hdT w hw hratio hL
  have hζ1 : ζ ≤ 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hη : 0 < (p - 2) / 3 := by positivity
  have hη1 : (p - 2) / 3 ≤ 1 := by linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  set u := ζ * ζ / K with hu_def
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hu_def, div_le_one hK0]; nlinarith
  have hξu : sparseXiLin K ζ p ≤ (p - 2) / 3 * u := by
    unfold sparseXiLin
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hu0.le hu1 (by omega)) hη.le
  have hux : (p - 2) / 3 * u = ζ * ζ * ((p - 2) / 3) / K := by rw [hu_def]; ring
  have hx0 : 0 < ζ * ζ * ((p - 2) / 3) / K := by positivity
  have hx1 : ζ * ζ * ((p - 2) / 3) / K ≤ 1 := by
    rw [← hux]; nlinarith
  have hξ0 : 0 < sparseXiLin K ζ p := by unfold sparseXiLin; positivity
  have hδξ : diffuseMargin (2 + 2 * (p - 2) / 3) p (sparseXiLin K ζ p) ≤ sparseXiLin K ζ p / 32 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hep : e * (p - 2) ≤ e := mul_le_of_le_one_right he.le (by linarith)
  have hsξ : s ≤ sparseXiLin K ζ p := by unfold highLam at hsl; linarith
  have hs1 : s ≤ 1 := by linarith
  have hn30 : big 30000 s ≤ n := (big_le_big (by norm_num) (by omega) hs0 le_rfl hs1).trans hn
  have hnS : big K (ζ * ζ * ((p - 2) / 3) / K) ≤ n :=
    (big_le_big hK1 (by omega) hs0 (hsξ.trans (hξu.trans hux.le)) hx1).trans hn
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_exp (by positivity)) hn
  have h8 : 8 / ζ ≤ (n : ℝ) ^ s := by
    refine pow_ge_of_big (K := 30000) (a := 8) (c := 1) (by norm_num) (by norm_num)
      (by norm_num) hs0 hs1 (by push_cast; linarith only [hs0]) ?_ ?_ hn30
    · rw [le_div_iff₀ hζ]; linarith only [hζ4]
    · rw [pow_one, div_le_div_iff₀ hζ hs0]; push_cast; nlinarith only [hsζ, hs0]
  have hP' : P ≤ (n : ℝ) ^ ((p - 2) / 3 * (ζ * ζ / K) ^ K) :=
    hP.trans (h8.trans (Real.rpow_le_rpow_of_exponent_le hn1 hsξ))
  have hζn : 1 ≤ ζ * n := by
    have hns : (n : ℝ) ^ s ≤ n := by
      calc (n : ℝ) ^ s ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hs1
        _ = n := Real.rpow_one _
    have h1 : 8 / ζ ≤ n := h8.trans hns
    rw [div_le_iff₀ hζ] at h1
    linarith only [h1]
  have hcong := hrec.largeCongruences hζ hζn
  obtain ⟨F, hF, hsp⟩ := sparse_tests_lin hS hζ hζ1 hζ hζ1 hη hη1 hnS A hrec.connected
    hrec.sync hcong hwT hdT hP'
  exact small_gauge c hrec.connected hζ1 hdense hζ1 hcong hp3 hξ0 hk F hF hsp he heδ heρ hε₀e
    hε₀d hεa hw hratio hL hs0 hsl hsε hsζ hsζ hks hn30

end Cerny.Effective.C2
