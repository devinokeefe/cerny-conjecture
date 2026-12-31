module

public import Cerny.Main
public import Cerny.Effective.Gauge
public import Cerny.Effective.Plateau
public import Cerny.Effective.LocalDrop
public import Cerny.Effective.Cores
public import Cerny.Effective.CaseAData
public import Cerny.Effective.C1.Big
public import Cerny.Effective.C1.FirstBig
public import Cerny.Effective.C1.LastWindow
public import Cerny.Effective.A.Selector
public import Cerny.Effective.C2.OneSize

/-!
# Case A at one size: windows, charts and the front half

The data structures (`Windows`, `ChartAt`, `SmallAt`, `FirstAt`, `SelectorAt`) are in
`Cerny/Effective/CaseAData.lean`. Each statement here is the single-size form of one step of
O'Keefe's Case A, proved from the following helper theorems:

* `windows_of_drop`: `C1.drop_big`;
* `chart_at`: `C2.chart_gauge` (plus the chart density);
* `small_at`: `C2.small_at_lin`, with the linear sparse law;
* `cheap_at`: `C2.cheap_gauge`;
* `first_at`: `C1.first_data`;
* `last_window_at`: the last window chosen after the chart below `n^2`;
* `selector_at`: `selector_core`;
* `large_support_at`: `B.large_support_core`.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny

universe u

variable {ι : Type u} {n : ℕ}

/-- Plateau windows from the Case B drop: FPL applied to a strict record, with the terminal
price bound `P ≤ 9/(ζ tol)`. -/
theorem windows_of_drop :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ δ c tol : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 0 < δ → δ ≤ 1 / 4 →
      0 < c → c ≤ 1 / 2 → 0 < tol → tol ≤ (ζ / K) ^ K →
      ∀ n : ℕ, big K (tol * δ * c ^ levels ζ) ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          ζ / 128 < A.rankR ⌊(n : ℝ) ^ (2 + δ)⌋₊ / n - A.rankR ⌊(n : ℝ) ^ (3 - δ / 2)⌋₊ / n →
            ∃ W : Windows A c tol, W.p₁ ≤ 2 + δ ∧ 3 - δ / 2 ≤ W.q₀ ∧
              (δ * c ^ levels ζ / K) ^ K ≤ W.width ∧ ζ ≤ (A.rank W.w : ℝ) / n ∧
              W.P ≤ 9 / (ζ * tol) := by
  refine ⟨217840000, by norm_num, fun ζ δ c tol hζ hζ4 hδ hδ4 hc0 hc1 htol htolK n hn ι _ A hrec
    ht hdrop => ?_⟩
  have hζ1 : ζ ≤ 1 := by linarith
  obtain ⟨-, p₀, p₁, q₀, q₁, x, z, k, P, w, hp0, hp01, hpq, hq01, hq1, hpst, hqfin, hpf, hqf, hk2,
    hxk, hP1, hP9, hw, -, hterm, hp1, hq0, hwid, hwr⟩ :=
    C1.drop_big ζ δ c tol (levels ζ) hζ hζ4 (C1.two_pow_levels hζ) hδ hδ4 hc0 hc1 htol
      (C1.le_of_gauge (by norm_num) hζ hζ1 htolK) n hn A hrec.connected hrec.sync ht hdrop
  obtain ⟨hwp, hwq⟩ := hwid 217840000 (by norm_num)
  exact ⟨⟨p₀, p₁, q₀, q₁, x, z, k, hp0, hp01, hpq, hq01, hq1, hpst, hqfin, hpf, hqf, hk2, hxk,
    P, hP1, w, hw, hterm⟩, hp1, hq0, le_min hwp hwq, hwr, hP9⟩

/-- Prop 10.1 at one size (`chart_at'`): the first chart at
the first window, with gain at least `expo K ζ · expo K ζ` (the local drop at density and class
exponent `ζ`), plateau end `W.p₁` and horizon exponent `ε₀`. The window must start within
`ε₀/64` of `2`, so that the grid base `n^{2+ε₀/64}` lies in it. -/
theorem chart_at :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ tol ε₀ : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 0 < tol → tol ≤ (ζ / K) ^ K →
      0 < ε₀ → ε₀ ≤ expo K ζ * expo K ζ →
      ∀ n : ℕ, big K ε₀ ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          ∀ {c : ℝ} (W : Windows A c tol), 64 * (W.p₀ - 2) ≤ ε₀ → ε₀ ≤ W.p₁ - 2 →
            ∃ ρ : ℝ, expo K ζ * expo K ζ ≤ ρ ∧ Nonempty (ChartAt A W ζ ρ W.p₁ ε₀) := by
  obtain ⟨KL, hKL, hL⟩ := local_drop_explicit.{u}
  refine ⟨512 * (KL + 96), by omega, fun ζ tol ε₀ hζ hζ4 htol htolK hε hερ n hn ι _ A hrec ht c
    W hstart hend => ?_⟩
  generalize hKdef : 512 * (KL + 96) = K at *
  have hζ1 : ζ ≤ 1 := by linarith
  have hK1 : 1 ≤ K := by omega
  have hKK : KL ≤ K := by omega
  have hρ : expo K ζ * expo K ζ ≤ expo KL ζ * expo KL ζ :=
    mul_le_mul (expo_anti hKK hζ) (expo_anti hKK hζ) (expo_pos _ _).le (expo_pos _ _).le
  -- `ε₀ ≤ ζ/4 ≤ 1`
  have he4 : expo K ζ ≤ 1 / 4 := expo_le_quarter (by omega) hζ hζ4
  have heζ : expo K ζ ≤ ζ := C2.expo_le_self hK1 hζ
  have hεζ : ε₀ ≤ ζ / 4 := by
    have : expo K ζ * expo K ζ ≤ ζ * (1 / 4) := mul_le_mul heζ he4 (expo_pos _ _).le hζ.le
    linarith
  have hε1 : ε₀ ≤ 1 := by linarith
  have htolζ : tol ≤ ζ / 512 := by
    have hK0 : (512 : ℝ) ≤ K := by rw [← hKdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) KL]
    have h1 : ζ / K ≤ ζ / 512 := div_le_div_of_nonneg_left hζ.le (by norm_num) hK0
    have h2 : (ζ / K) ^ K ≤ ζ / K :=
      pow_le_of_le_one (by positivity) ((div_le_one (by linarith)).mpr (by linarith)) (by omega)
    linarith
  set h := ε₀ / 16 with hh
  have hh0 : 0 < h := by positivity
  -- the threshold of `chart_at'`
  have hbig : big (KL + 96) (h ^ 2) ≤ n := by
    refine le_trans ?_ hn
    unfold big
    apply Real.exp_le_exp.mpr
    have hKε : (1 : ℝ) ≤ (K : ℝ) / ε₀ := by
      rw [le_div_iff₀ hε]
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      linarith
    have e1 : ((KL + 96 : ℕ) : ℝ) / h ^ 2 ≤ ((K : ℝ) / ε₀) ^ 2 := by
      have hl : ((KL + 96 : ℕ) : ℝ) / h ^ 2 = 256 * ((KL + 96 : ℕ) : ℝ) / ε₀ ^ 2 := by
        rw [hh]; field_simp; ring
      rw [hl, div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hk : (K : ℝ) = 512 * ((KL + 96 : ℕ) : ℝ) := by rw [← hKdef]; push_cast; ring
      have h96 : (1 : ℝ) ≤ ((KL + 96 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ KL + 96)
      rw [hk]
      nlinarith
    calc (((KL + 96 : ℕ) : ℝ) / h ^ 2) ^ (KL + 96) ≤ (((K : ℝ) / ε₀) ^ 2) ^ (KL + 96) :=
          pow_le_pow_left₀ (by positivity) e1 _
      _ = ((K : ℝ) / ε₀) ^ (2 * (KL + 96)) := by rw [← pow_mul]
      _ ≤ ((K : ℝ) / ε₀) ^ K := pow_le_pow_right₀ hKε (by omega)
  -- the rank floor at `2 + h/4`
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_exp (by positivity)) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hhalf : 2 / ζ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hb : big 2 ((1 / 2) / (2 / ζ)) ≤ n := by
      refine le_trans (big_le_big (by norm_num) (by omega) hε ?_ ?_) hn
      · rw [div_div_eq_mul_div]; linarith
      · rw [div_div_eq_mul_div]; linarith
    exact le_rpow_of_big le_rfl (by norm_num) (by norm_num)
      (by rw [le_div_iff₀ hζ]; linarith) hb
  have hfloor : ζ * n ≤ A.rankR (powerBudget n (2 + h / 4)) := by
    apply A.rankR_ge_of_budget hrec.sync ht
    have h1 : (powerBudget n (2 + h / 4) : ℝ) ≤ (n : ℝ) ^ (5 / 2 : ℝ) :=
      (powerBudget_le _).trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    have h2 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hn0]; norm_num
    have h3 : (n : ℝ) ^ 3 = (n : ℝ) ^ (3 : ℝ) := by norm_cast
    have h4 : 2 ≤ ζ * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hζ] at hhalf; linarith
    rw [h3, h2]
    have h5 : 0 ≤ (n : ℝ) ^ (5 / 2 : ℝ) := by positivity
    nlinarith
  -- the window points
  have hp₀ : W.p₀ ≤ 2 + h / 4 := by rw [hh]; linarith
  have hp₁ : 2 + h ≤ W.p₁ := by rw [hh]; linarith
  have hq₀ : W.p₀ ≤ W.p₁ - ε₀ / 4 := by linarith
  have f1 := W.flat_first (2 + h / 4) hp₀ (by linarith)
  have f2 := W.flat_first (2 + h) (by linarith) hp₁
  have f3 := W.flat_first (W.p₁ - ε₀ / 4) hq₀ (by linarith)
  unfold prof at f1 f2 f3
  rw [abs_le] at f1 f2 f3
  -- the coarse inequality
  have hcoarse : 64 * (A.rankR (powerBudget n (2 + h / 4)) -
      A.rankR (powerBudget n (W.p₁ - ε₀ / 4))) ≤
      A.rankR (powerBudget n (W.p₁ - ε₀ / 4)) / 2 := by
    have g1 : A.rankR (powerBudget n (2 + h / 4)) ≤ (W.x + tol) * n := by
      have h' : A.rankR (powerBudget n (2 + h / 4)) / n ≤ W.x + tol := by linarith [f1.2]
      rwa [div_le_iff₀ hn0] at h'
    have g2 : (W.x - tol) * n ≤ A.rankR (powerBudget n (W.p₁ - ε₀ / 4)) := by
      have h' : W.x - tol ≤ A.rankR (powerBudget n (W.p₁ - ε₀ / 4)) / n := by linarith [f3.1]
      rwa [le_div_iff₀ hn0] at h'
    have g3 : ζ ≤ W.x + tol := by
      have := hfloor.trans g1
      exact le_of_mul_le_mul_right (by linarith) hn0
    nlinarith
  obtain ⟨q, hone, hdense, hs0, hH⟩ := C2.chart_at' hKL hL ζ hζ hζ4 W.p₁ ε₀ h hh0
    (by linarith) (by rw [hh]; linarith) (by rw [hh]; linarith) n hbig ι A hrec ht hcoarse
  refine ⟨_, hρ, ⟨⟨q, hone, hdense, ?_⟩⟩⟩
  -- the chart density
  have hopt := hone.good.select.optimal
  have hT1 : A.rankR q.T ≤ A.rankR (powerBudget n (2 + h / 4)) := by
    rw [← hs0]; exact A.rankR_antitone hone.good.select.left
  have hT2 : A.rankR (powerBudget n (2 + h)) ≤ A.rankR q.T := by
    rw [← hH]; exact A.rankR_antitone hone.good.short
  rw [hopt, abs_le]
  constructor
  · have := f2.1
    rw [neg_le_sub_iff_le_add] at this ⊢
    have h5 : A.rankR (powerBudget n (2 + h)) / n ≤ A.rankR q.T / n :=
      div_le_div_of_nonneg_right hT2 hn0.le
    linarith
  · have := f1.2
    have h5 : A.rankR q.T / n ≤ A.rankR (powerBudget n (2 + h / 4)) / n :=
      div_le_div_of_nonneg_right hT1 hn0.le
    linarith

/-- The margin of case (G) at the plateau end `p` (`small_at_lin`): the margin of
`diffuse_setup` at `(2 + 2(p-2)/3, p)`, with the linear sparse exponent
`(p-2)/3 · (ζ²/M)^M` of `SparseExplicitLinear M` at density and class exponent `ζ`. -/
noncomputable def smallMargin (M : ℕ) (ζ p : ℝ) : ℝ :=
  Cerny.Effective.Diffuse.diffuseMargin (2 + 2 * (p - 2) / 3) p (C2.sparseXiLin M ζ p)

/-- §11–12 at one size (`small_at_lin`): the high-count branch is excluded at the
single margin `smallMargin M ζ p`, so returns into the first chart at `n^{2+(p-2)/3}` are few
and cheap. Inputs: a terminal price minimizer `wT` with `P ≤ 8/ζ` (for the sparse law) and a
last-window price minimizer `w` at exponent `3 - e/2` whose rank has a ratio within `1/10` of
an integer to the chart image. The margin, `e` and `ε₀` are linear in `p - 2`. -/
theorem small_at :
    ∃ K M : ℕ, 0 < K ∧ 0 < M ∧ ∀ ζ s tol ρ p ε₀ e P : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 2 < p → p ≤ 3 →
      0 < e → e ≤ smallMargin M ζ p / 24 → e ≤ ρ / 8 → ε₀ ≤ e →
      ε₀ ≤ 48 * smallMargin M ζ p → ε₀ / 2 ≤ (p - 2) / 3 →
      0 < s → s ≤ Cerny.Effective.High.highLam e p → s ≤ ε₀ / 4 → s ≤ ζ → P ≤ 8 / ζ →
      ∀ n : ℕ, big K s ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)), A.StrictRecord ζ →
          ∀ wT : List ι, A.PriceMinimizer (P / (n : ℝ) ^ 2) wT → ζ * (n : ℝ) ≤ A.rank wT →
          ∀ {c : ℝ} (W : Windows A c tol) (C : ChartAt A W ζ ρ p ε₀) (k : ℕ) (w : List ι),
            1 ≤ k → (k : ℝ) ≤ 2 / s → A.PriceMinimizer ((n : ℝ) ^ (1 - (3 - e / 2))) w →
            |((A.fullImage C.q.B).card : ℝ) / A.rank w - k| ≤ 1 / 10 →
            (w.length : ℝ) ≤ (n : ℝ) ^ (3 - e) →
              SmallAt A C.q.B (2 + (p - 2) / 3) (smallMargin M ζ p) := by
  obtain ⟨KS, hKS, hS⟩ := sparse_explicit_linear.{u}
  exact ⟨KS + 30000, KS, by omega, hKS, fun ζ s tol ρ p ε₀ e P hζ hζ4 hp hp3 he heδ heρ hε₀e hε₀d
    hεa hs hsl hsε hsζ hP n hn ι _ A hrec wT hwT hdT c W C k w hk hks hw hratio hL =>
    C2.small_at_lin hKS hS ζ ρ p ε₀ e s P k hζ hζ4 hp hp3 hk he heδ heρ hε₀e hε₀d hεa hs hsl hsε
      hsζ hks hP n hn ι A hrec C.q C.one C.dense wT hwT hdT w hw hratio hL⟩

/-- The sub-quadratic mixer at one size (`cheap_gauge`;
`Cerny.CaseASequence.SmallReturns.cheap`): few cheap returns into a dense chart word with a
pair choice give a mixer of length `n^{2-σ}`, `σ = min(1/100, γ/80)`. -/
theorem cheap_at :
    ∃ K : ℕ, 0 < K ∧ ∀ s γ α p : ℝ, 0 < s → s ≤ γ → s ≤ α → γ ≤ 1 → α ≤ 1 → 2 ≤ p →
      ∀ n : ℕ, big K s ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)), A.StronglyConnected →
        ∀ B : List ι, SmallAt A B p γ → α * (n : ℝ) ≤ A.rank B →
          Short.PairChoice A B (n ^ 2) (powerBudget n (1 + C2.cheapSigma γ)) →
            HasMixer A (powerBudget n (2 - C2.cheapSigma γ)) ((n : ℝ) ^ (-12 : ℝ)) :=
  ⟨200, by norm_num, fun _ _ _ _ hs hsγ hsα hγ1 hα1 hp _ hn _ _ _ hc _ hsmall hdense hpair =>
    C2.cheap_gauge hs hsγ hsα hγ1 hα1 hn hc hsmall hp hpair hdense⟩

/-- The chart below `n^2` at one size (`first_big_gen`): a chart word below `n^2`, on a flat
interval `[2 - 40ξ, 2 - 40 c₃ ξ]`, whose returns lose at most `τ n`. The cost of `τ` enters
only through `log (2/τ)`. -/
theorem first_at :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ s tol t τ : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 0 < s → s ≤ ζ → 0 < tol →
      tol ≤ s → 1 < t → t ≤ 2 - s → 0 < τ → τ ≤ 1 →
      ∀ n : ℕ, big K (s * tol) ≤ n → (K / s) ^ K * Real.log (2 / τ) ≤ Real.log n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          HasMixer A (powerBudget n t) ((n : ℝ) ^ (-12 : ℝ)) →
            ∃ (x ξ : ℝ) (f : FirstAt A x ξ τ tol), (s / K) ^ K ≤ ξ ∧ ξ ≤ 1 / 4 ∧
              t < 2 - 40 * ξ ∧
              (∀ h, 2 - 40 * ξ ≤ h → h ≤ 2 - 40 * windowRatio * ξ → |prof A h - x| ≤ tol) ∧
              CoarseBelowTwo A f.a ξ := by
  have hE : ∀ (s : ℝ) (L : ℕ), 0 < s → (2 : ℝ) ^ L ≤ 2 / s →
      (s / 2) ^ 2432 ≤ (1 / 2 ^ 19 : ℝ) ^ (128 * L) := by
    intro s L hs hL
    have h1 : s / 2 ≤ (1 / 2 : ℝ) ^ L := by
      rw [one_div_pow, le_div_iff₀ (by positivity)]
      calc s / 2 * 2 ^ L ≤ s / 2 * (2 / s) := by gcongr
        _ = 1 := by field_simp
    calc (s / 2) ^ 2432 ≤ ((1 / 2 : ℝ) ^ L) ^ 2432 := pow_le_pow_left₀ (by positivity) h1 _
      _ = (1 / 2 ^ 19 : ℝ) ^ (128 * L) := by
        rw [show (1 / 2 ^ 19 : ℝ) = (1 / 2) ^ 19 by norm_num, ← pow_mul, ← pow_mul]
        congr 1
        ring
  refine ⟨8192 * (2432 + 2), by norm_num, fun ζ s tol t τ hζ hζ4 hs hsζ htol htols ht1 ht2 hτ
    hτ1 n hn hlogτ ι _ A hrec ht hm => ?_⟩
  obtain ⟨ξ, a, G, hξ, hξ4, htξ, hden, hroute, hroom, hdef, hmix, hret, hshort, hflat, hco⟩ :=
    C1.first_big_gen 2432 (by norm_num) hE ζ s tol t τ hζ hζ4 hs hsζ htol htols ht1 ht2 hτ hτ1
      n hn hlogτ A hrec.connected hrec.sync ht hm
  exact ⟨_, ξ, ⟨a, G, _, _, _, hden, hroute, hroom, hdef, hmix, hret, hshort⟩, hξ, hξ4, htξ,
    hflat, hco⟩

/-- The last window at one size (`last_window_raw`),
chosen after a parameter `g`: a window `[q₀, q₁]` flat within `tol`, within `g` of `3`, and a
price minimizer `w` at exponent `3 - e/2`, with `e ≤ g`, whose rank has a ratio within `1/10` of
an integer `k` to every set of density close to the first window's level, with `|w| ≤ n^{3-e}`
and `n^{e/2-2}|w| ≤ τn`. The width and `e` are at least `(ζ/K)^K · g`, linear in `g`. The first
window must be at least `g` wide (the integer ratio of Lemma 3.4 needs flatness over a width of
about `log_n (4 + J)` there). The uses: the selector window (`selector_at`), the high-branch
price (`small_at`) and the terminal word of `large_support_at` (with `p = n^{e/2-2}`). -/
theorem last_window_at :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ tol g τ : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 0 < tol → tol ≤ (ζ / K) ^ K →
      0 < g → g ≤ (ζ / K) ^ K → 0 < τ → τ ≤ 1 →
      ∀ n : ℕ, big K (tol * g) ≤ n → (K / g) ^ K * Real.log (2 / τ) ≤ Real.log n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          ∀ {c : ℝ} (W : Windows A c tol), g ≤ W.p₁ - W.p₀ →
            ∃ (q₀ q₁ z e : ℝ) (k : ℕ) (w : List ι),
              3 - g ≤ q₀ ∧ q₀ < q₁ ∧ q₁ < 3 ∧ 3 - q₁ ≤ (q₁ - q₀) / 8 ∧
              (ζ / K) ^ K * g ≤ q₁ - q₀ ∧
              (∀ h, q₀ ≤ h → h ≤ q₁ → |prof A h - z| ≤ tol) ∧
              (ζ / K) ^ K * g ≤ e ∧ e ≤ g ∧
              A.PriceMinimizer ((n : ℝ) ^ (1 - (3 - e / 2))) w ∧
              1 ≤ k ∧ (k : ℝ) ≤ 2 / ζ ∧
              (∀ B : List ι, |(A.rank B : ℝ) / n - W.x| ≤ tol →
                |((A.fullImage B).card : ℝ) / A.rank w - k| ≤ 1 / 10) ∧
              (w.length : ℝ) ≤ (n : ℝ) ^ (3 - e) ∧
              (n : ℝ) ^ (1 - (3 - e / 2)) * w.length ≤ τ * n :=
  ⟨640, by norm_num, fun ζ tol g τ hζ hζ4 htol htolK hg hgK hτ hτ1 n hn hlogτ ι _ A hrec ht c W
    hgW => C1.last_window_raw ζ tol g τ hζ hζ4 htol (by exact_mod_cast htolK) hg
      (by exact_mod_cast hgK) hτ hτ1 n (by exact_mod_cast hn) (by exact_mod_cast hlogτ) A
      hrec.connected hrec.sync ht W.p₀ W.p₁ W.x W.two_lt.le hgW
      (W.middle.trans (W.last_lt.trans W.lt_three)).le W.flat_first⟩

/-- The common selector at one size (`selector_core`;
`Cerny.Rowan.selector_of_pair`), on a flat last window `[q₀, q₁]` with value `z` that reaches
within `(ζ/K)^K` of `3`. -/
theorem selector_at :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ s tol : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 0 < s → s ≤ 1 / 4 →
      0 < tol → tol ≤ (s / K) ^ K → ∀ Kt : ℕ, 1 ≤ Kt →
      ∀ n : ℕ, big K (tol * s / Kt) ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          ∀ q₀ q₁ z c : ℝ, q₀ < q₁ → q₁ < 3 → 3 - q₁ ≤ c * (q₁ - q₀) → c ≤ 1 / 8 →
            3 - q₀ ≤ (ζ / K) ^ K → s ≤ q₁ - q₀ →
            (∀ h, q₀ ≤ h → h ≤ q₁ → |prof A h - z| ≤ tol) →
            ∃ θ : ℝ, (s / K) ^ K ≤ θ ∧ Nonempty (SelectorAt A z θ (2 * tol) Kt) := by
  obtain ⟨KS, hKS, hS⟩ := sparse_explicit.{u}
  refine ⟨16 * KS + 200, by omega, fun ζ s tol hζ hζ1 hs hs1 htol htolK Kt hKt n hn ι _ A hrec
    hrt q₀ q₁ z c hq hq3 hfin hc hclose hsw hflat => ?_⟩
  obtain ⟨θ, hθ, D, hd, hl, ht⟩ := selector_core.{u} hKS hS ζ s tol hζ hζ1 hs hs1 htol htolK Kt
    hKt n hn ι A hrec hrt q₀ q₁ z c hq hq3 hfin hc hclose hsw hflat
  exact ⟨θ, hθ, ⟨⟨D, hd, hl, ht⟩⟩⟩

/-- Large support of the selector's null space on the chart below `n^2` (
`large_support_core`; `Cerny.Rowan.First.large_support`). -/
theorem large_support_at :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ s tol x ξ τ θ : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 0 < s → s ≤ ζ →
      s ≤ ξ → ξ ≤ 1 / 4 → 0 < τ → τ ≤ Real.exp (-((K / s) ^ K)) →
      ∀ n : ℕ, big K s ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          ∀ (f : FirstAt A x ξ τ tol) {z : ℝ} {Kt : ℕ} (S : SelectorAt A z θ (2 * tol) Kt),
            8 ≤ ζ * Kt →
            (∃ (p : ℝ) (w : List ι), A.PriceMinimizer p w ∧ 1 / (n : ℝ) ^ 2 ≤ p ∧
              p * (n : ℝ) ^ (2 - ξ / 2) ≤ 1 ∧ p * w.length ≤ τ * n) →
            (((A.fullImage f.a) \ Rowan.possible (A.fullImage f.a) (Rowan.Null A S.D)).card : ℝ) ≤
              2 * ((A.fullImage f.a).card * f.ρ + 4 * f.d) := by
  obtain ⟨K, hK, h⟩ := B.large_support_core.{u}
  refine ⟨2 * K, by omega, fun ζ s tol x ξ τ θ hζ hζ4 hs hsζ hsξ hξ4 hτ hτK n hn ι _ A hrec ht f z
    Kt S hKt ⟨p, w, hw, hp1, hp2, hp3⟩ => ?_⟩
  have hξ : 0 < ξ := hs.trans_le hsξ
  have hss : s * s ≤ ζ * ξ := mul_le_mul hsζ hsξ hs.le hζ.le
  have hs1 : s ≤ 1 := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  -- `(K/(ζξ))^K ≤ (2K/s)^(2K)`
  have hgauge : ((K : ℝ) / (ζ * ξ)) ^ K ≤ (((2 * K : ℕ) : ℝ) / s) ^ (2 * K) := by
    have h1 : (K : ℝ) / (ζ * ξ) ≤ K / (s * s) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hss
    have h2 : (K : ℝ) / (s * s) ≤ (((2 * K : ℕ) : ℝ) / s) ^ 2 := by
      push_cast
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hk : (K : ℝ) ≤ (2 * K) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hk (mul_self_nonneg s), mul_self_nonneg s]
    calc ((K : ℝ) / (ζ * ξ)) ^ K ≤ ((((2 * K : ℕ) : ℝ) / s) ^ 2) ^ K :=
          pow_le_pow_left₀ (by positivity) (h1.trans h2) K
      _ = (((2 * K : ℕ) : ℝ) / s) ^ (2 * K) := by rw [← pow_mul]
  have hτ' : τ ≤ Real.exp (-(((K : ℝ) / (ζ * ξ)) ^ K)) :=
    hτK.trans (Real.exp_le_exp.mpr (neg_le_neg hgauge))
  have hn' : big K (ζ * ξ) ≤ n := by
    refine le_trans ?_ hn
    unfold big
    exact Real.exp_le_exp.mpr hgauge
  exact h ζ ξ τ hζ hζ4 hξ hξ4 hτ hτ' n hn' hrec ht f.route f.room f.deficit f.mix f.short f.returns
    hw hp1 hp2 hp3 S.D (by linarith) S.tests

end Cerny.Effective
