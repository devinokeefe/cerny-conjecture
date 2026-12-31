module

public import Cerny.Main
public import Cerny.Effective.Interfaces
public import Cerny.Effective.Vendor.C2.ChartOne

/-!
# The first chart at one size (modified copy of CorrectionScaleAnchor, CorrectionScaleFirst,
CorrectionScaleGeometry and RecordsPowers.eventually_iteration_index)

`Cerny.Scale.Anchor.approx` chooses a chart point along a sequence; its inputs are the local
drop (`Local.Drop`, uniform with hidden constants), the coarse plateau, and the eventual grid
geometry. Here everything is at one automaton:

* `iteration_index_at`: `eventually_iteration_index` with the size condition
  `2 log₂ n ≤ n^δ`;
* `geometry_at`: `eventually_geometry` with `b = h/4`, `k = ⌊4/h⌋₊ + 1`, `a = b/(k+1)` and
  four size conditions;
* `chart_one`: `Anchor.approx` at one size. The local drop is the interface
  `LocalDropExplicit K`, at density `α` and class exponent `β`; its exponent
  `ρ = expo K α · expo K β` is the gain of the chart. The coarse window `[n^{2+h/4}, n^{p'}]`,
  `p' = p - ε₀/4`, and the rank floor at `n^{2+h}` are inputs. The grid base is
  `⌊n^{2+h/4}⌋` and the horizon `⌊n^{2+h}⌋`, so with `Selected.optimal` the chart rank is
  `minRank T` for a length `T` between them (the fine chart density follows from fine flatness
  there).
-/

@[expose] public section

namespace Cerny.Effective.Scale

open Cerny Cerny.Scale Cerny.RankGrowth Cerny.Effective Real

universe u

variable {n : ℕ} {ι : Type u}

/-- `Cerny.RankGrowth.eventually_iteration_index` at one size. -/
theorem iteration_index_at {δ : ℝ} (hδ : 0 ≤ δ) (hn : 1 ≤ n)
    (h1 : 2 * (Real.log n / Real.log 2) ≤ (n:ℝ) ^ δ) :
    ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ δ ∧ n ≤ 2 ^ (2 ^ i) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near hl (by norm_num : (1 : ℝ) < 2)
  refine ⟨i, hi, ?_⟩
  have hlt : Real.log n / Real.log 2 < 2 ^ i := by
    rw [pow_succ] at hi'
    linarith
  have hlt' : Real.log n < 2 ^ i * Real.log 2 := by rwa [div_lt_iff₀ hl2] at hlt
  have hpow : (n : ℝ) < 2 ^ (2 ^ i) := by
    have hn0 : (0 : ℝ) < n := by linarith
    rw [← Real.exp_log hn0]
    calc Real.exp (Real.log n) < Real.exp (2 ^ i * Real.log 2) := Real.exp_lt_exp.mpr hlt'
      _ = (2 : ℝ) ^ (2 ^ i) := by
        rw [show (2:ℝ) ^ i = ((2 ^ i : ℕ) : ℝ) by push_cast; rfl, ← Real.log_pow,
          Real.exp_log (by positivity)]
  exact_mod_cast hpow.le

/-- The grid exponent `k` of `eventually_geometry` at exponent `h`. -/
noncomputable def geomK (h : ℝ) : ℕ := ⌊1 / (h / 4)⌋₊ + 1

/-- The grid spacing `a` of `eventually_geometry` at exponent `h`. -/
noncomputable def geomA (h : ℝ) : ℝ := (h / 4) / ((geomK h : ℝ) + 1)

/-- `Cerny.Scale.eventually_geometry` at one size. -/
theorem geometry_at {h : ℝ} (hh : 0 < h) (hn : 5 ≤ n)
    (ht : 2 ≤ (n:ℝ) ^ (geomA h / 2)) (ht' : 400 ≤ (n:ℝ) ^ (h / 4))
    (hidx : 2 * (Real.log n / Real.log 2) ≤ (n:ℝ) ^ (geomA h / 2)) :
    ∃ i : ℕ,
      3 * times n (geomA h) (h / 4) (geomK h) ≤ powerBudget n (2 + h) ∧
      ∀ (A : DFA ι (Fin n)),
        20 ≤ A.rankR (times n (geomA h) (h / 4) (geomK h)) - A.rankR (powerBudget n (2 + h)) →
        64 * (A.rankR (times n (geomA h) (h / 4) 0) - A.rankR (powerBudget n (2 + h))) ≤
          A.rankR (powerBudget n (2 + h)) / 2 →
        Grid A (times n (geomA h) (h / 4)) (geomK h) i (powerBudget n (2 + h))
          ((n:ℝ) ^ (h / 4)) := by
  set b := h / 4 with hb_def
  set k := geomK h
  set a := geomA h
  have hb : 0 < b := by positivity
  have hk : 1 / b < k := by simp only [k, geomK]; push_cast; exact Nat.lt_floor_add_one _
  have ha : 0 < a := by simp only [a, geomA]; positivity
  have he : 3 * b + ((k:ℝ)+1) * a ≤ h := by
    simp only [a, geomA]
    rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) + 1 ≠ 0)]
    linarith
  obtain ⟨i, hi, hstep⟩ := iteration_index_at (by positivity) (by omega) hidx
  have hi' : 3 ≤ 2^i := by
    by_contra! h
    have hl : (2:ℕ)^(2^i) ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hr := Real.one_le_rpow hn' hb.le
  have hroom := time_room hn' ha.le hb.le hi ht ht' he
  refine ⟨i, time_separation hr hi' hroom, fun A hl hs => ⟨time_base hn' ha.le hb.le _,
    fun j _ => time_spacing hn' ha.le hb.le hi ht j, hi', hstep, hr, ?_, hroom, hl, hs⟩⟩
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have hu := Real.rpow_le_rpow_of_exponent_le hn'
    (show (1:ℝ) ≤ b*k by linarith only [(div_lt_iff₀ hb).mp hk])
  rwa [Real.rpow_one] at hu

/-- `Cerny.Scale.Anchor.approx` at one size: a first chart with gain exponent
`ρ = expo K α · expo K β`. -/
theorem chart_one {K : ℕ} (hK : LocalDropExplicit.{u} K) {α β p ε₀ h : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hn : big K (expo K α * expo K β) ≤ n) [Fintype ι] (A : DFA ι (Fin n))
    (hc : A.StronglyConnected) (hs : A.Synchronizing) (hcong : A.LargeCongruences β)
    (hh : 0 < h) (hhρ : h ≤ expo K α * expo K β) (hhε : h ≤ ε₀ / 4)
    (hhp : 2 + h ≤ p - ε₀ / 4)
    (hfloor : α * n ≤ (A.minRank (powerBudget n (2 + h)) : ℝ))
    (hcoarse : 64 * (A.rankR (powerBudget n (2 + h / 4)) -
        A.rankR (powerBudget n (p - ε₀ / 4))) ≤ A.rankR (powerBudget n (p - ε₀ / 4)) / 2)
    (hn5 : 5 ≤ n) (ht : 2 ≤ (n:ℝ) ^ (geomA h / 2)) (ht' : 400 ≤ (n:ℝ) ^ (h / 4))
    (hidx : 2 * (Real.log n / Real.log 2) ≤ (n:ℝ) ^ (geomA h / 2))
    (h20 : 20 ≤ (n:ℝ) ^ (expo K α * expo K β))
    (hroute : 13 * Nat.clog 2 n * n ^ 2 ≤ powerBudget n (2 + h / 4)) :
    ∃ q : Point ι, ChartOne A q (expo K α * expo K β) p ε₀ ∧ α * n ≤ A.rank q.B ∧
      q.s 0 = powerBudget n (2 + h / 4) ∧ q.H = powerBudget n (2 + h) := by
  set ρ := expo K α * expo K β with hρ_def
  have hρ : 0 < ρ := mul_pos (expo_pos K α) (expo_pos K β)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨i, hwidth, hg⟩ := geometry_at (ι := ι) hh hn5 ht ht' hidx
  -- the local drop at every t with 3t ≤ n^{2+h}
  have hgain : ∀ t : ℕ, 3 * t ≤ powerBudget n (2 + h) →
      (n : ℝ) ^ ρ < A.rankR t - A.rankR (powerBudget n (2 + h)) := by
    intro t ht3
    have hs3 : 3 * (t:ℝ) ≤ (n:ℝ) ^ (2 + h) := by
      have hu : ((3*t:ℕ):ℝ) ≤ (powerBudget n (2+h):ℝ) := Nat.cast_le.mpr ht3
      push_cast at hu
      exact hu.trans (Nat.floor_le (by positivity))
    have hz : (n:ℝ) ^ (-ρ) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (neg_nonpos.mpr hρ.le)
    have he := hK α β hα hα1 hβ hβ1 n hn ι A hc hs hcong t ((n:ℝ) ^ (2 + h))
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (Nat.cast_nonneg _)
      ((show (t:ℝ) ≤ (n:ℝ) ^ (2 + h) by linarith [Nat.cast_nonneg (α := ℝ) t]).trans
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)))
      ((mul_le_mul_of_nonneg_right (show 2 + (n:ℝ) ^ (-ρ) ≤ 3 by linarith)
        (Nat.cast_nonneg t)).trans hs3) hfloor
    rw [Nat.floor_natCast] at he
    exact he
  have hloss := hgain _ hwidth
  have hband : 64 * (A.rankR (times n (geomA h) (h / 4) 0) - A.rankR (powerBudget n (2 + h))) ≤
      A.rankR (powerBudget n (2 + h)) / 2 := by
    rw [times_zero]
    have := A.rankR_antitone (powerBudget_mono hn1 hhp)
    linarith
  have g := hg A (h20.trans hloss.le) hband
  obtain ⟨T, B, hsel⟩ := g.choose hc
  have hu := hloss.le.trans hsel.gain
  have ht'' := hsel.right.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans hwidth)
  refine ⟨⟨B, times n (geomA h) (h / 4), geomK h, i, powerBudget n (2 + h), T⟩,
    ⟨hρ, ⟨hsel, ht'', g.base, g.large, hu, h20.trans hu⟩, ?_, ?_, ?_⟩, ?_, times_zero _ _ _, rfl⟩
  · exact (show 13 * Nat.clog 2 n * n ^ 2 ≤ times n (geomA h) (h / 4) 0 by
      rwa [times_zero]).trans hsel.left
  · exact powerBudget_mono hn1 (by linarith)
  · change 64 * (A.rankR (times n (geomA h) (h / 4) 0) - _) ≤ _
    rw [times_zero]; exact hcoarse
  · change α * n ≤ (A.rank B : ℝ)
    rw [hsel.optimal]
    have := A.rankR_antitone (show T ≤ powerBudget n (2 + h) from ht'')
    unfold DFA.rankR at this ⊢
    linarith

end Cerny.Effective.Scale
