module

public import Cerny.Main
public import Cerny.Effective.Vendor.C2.AmplifyAt
public import Cerny.Effective.Vendor.C2.WeightAt
public import Cerny.Effective.Vendor.C2.DiffuseAt

/-!
# The high-count branch is excluded at one size (case (G))

Single-size rewrite of the sequence arguments in `Cerny/RecordsMarkResult.lean`,
`Cerny/PulseResult.lean` and `Cerny/RecordsWeightResult.lean`.

The single-size form of `Cerny.CaseASequence.no_large` with the count hypothesis at one margin
(`single_margin`): `Weight.calibration` and `Weight.base` give `BaseAt` at class exponent
`δ/2`; the explicit amplification raises it to the list exponent `a_L + e`; and
`Pulse.no_lists` at `h = 2 + e` refutes the resulting lists. Here `a_L = log_n d` is the loss
exponent of the chart at `n^{2+e}` at this size (in the sequence proof, the limit `α(h)`).

All exponents are explicit: `δ = diffuseMargin h_d p ξ`, `e ≤ min(δ/24, ρ/8)` (so also
`e < (p-2)/3072`),
`ℓ = 3 - e/2`, the list exponent `x = min(δ/8, ρ/8)`, the calibration margin `e/4`, the base
margin `e/16`, and the amplification margin at least `e(p-2)/9728` (`amp_lower`). The chart
parameter only needs `ε₀ ≤ e`: the step exponent of the amplification is at least
`min(ρ/4, (p-2)/162)/2` (`ampA_lower`), with no factor `e`.
-/

@[expose] public section

namespace Cerny.Effective.High

open Cerny Cerny.Pulse Cerny.Weight Cerny.Rowan Stat Real
open Cerny.Effective.Pulse Cerny.Effective.Weight Cerny.Effective.Diffuse Cerny.Effective.Scale

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {q : Scale.Point ι}

/-- The exponent of the single size condition of the amplification. -/
noncomputable def highLam (e p : ℝ) : ℝ := e * (p - 2) / 9728

set_option maxHeartbeats 1000000 in
theorem high_branch_at {ρ p ε₀ α κ a hd ξ e : ℝ} {k m J : ℕ}
    (c : ChartOne A q ρ p ε₀) (hc : A.StronglyConnected) (hn2 : 2 ≤ n)
    (h80 : 80 ≤ (n:ℝ) ^ (ε₀ / 4)) (hε₀ : 0 < ε₀)
    (hα : 0 < α) (hα1 : α ≤ 1) (hdense : α * n ≤ A.rank q.B)
    (hκ : 0 < κ) (hcong : A.LargeCongruences κ)
    (hp3 : p ≤ 3) (ha : 2 < a) (hah : a < hd) (hhp : hd < p) (hξ : 0 < ξ) (hk : 1 ≤ k)
    (F : Draw ι) (hF : ∀ j, (F.word j).length ≤ powerBudget n a)
    (hs : SparseLaw A F.law F.word (powerBudget n ξ) ((n:ℝ) ^ (-ξ)))
    (hcount : (n:ℝ) ^ (1 - diffuseMargin hd p ξ) <
      Real.log (A.orderedReturns q.B (powerBudget n a)).card)
    (he : 0 < e) (heδ : e ≤ diffuseMargin hd p ξ / 24) (heρ : e ≤ ρ / 8)
    (hε₀e : ε₀ ≤ e)
    (hε₀d : ε₀ ≤ 48 * diffuseMargin hd p ξ) (hεa : ε₀ / 2 ≤ a - 2)
    {w : List ι} (hw : A.PriceMinimizer ((n:ℝ) ^ (1 - (3 - e / 2))) w)
    (hratio : |((A.fullImage q.B).card : ℝ) / A.rank w - k| ≤ 1 / 10)
    (hL : (w.length : ℝ) ≤ (n:ℝ) ^ (3 - e))
    (hm : 1 < e / 4 * m) (hJ : 1 ≤ J) (hcJ : 1 / (4 * (J:ℝ)) ≤ lower m k / 8)
    -- size conditions of the diffuse setup
    (hc2 : 2 ≤ (n:ℝ) ^ ((a - 2) / 2))
    (hb₁ : (k:ℝ) ^ 2 ≤ (n:ℝ) ^ diffuseMargin hd p ξ)
    (hb₂ : 128 ≤ (n:ℝ) ^ diffuseMargin hd p ξ)
    (hb₃ : 128 * log n ≤ (n:ℝ) ^ diffuseMargin hd p ξ)
    (hx : 1 / α ≤ (n:ℝ) ^ diffuseMargin hd p ξ) (he4 : 4 ≤ (n:ℝ) ^ (hd - a))
    -- size conditions of the calibration and the base
    (hfloor : 2 * ((m:ℝ) + 7) / α ≤ (n:ℝ) ^ (e / 4)) (hM : (m:ℝ) + 4 ≤ (n:ℝ) ^ (e / 4))
    (hC : 14 * penalty k (radius J) ≤ (n:ℝ) ^ (e / 4))
    (hE : 32 * (J:ℝ) * (m + 4 : ℝ) ≤ (n:ℝ) ^ (e / 4))
    (hr : 1 + 2 * (16 * (k + 1 : ℝ) / lower m k * (2 + k)) ≤ (n:ℝ) ^ (e / 16))
    (hk3 : 3 ≤ (n:ℝ) ^ (diffuseMargin hd p ξ / 2))
    (hm5 : 5 / lower m k ≤ (n:ℝ) ^ diffuseMargin hd p ξ)
    -- size conditions of the amplification
    (hs₁ : 3200 / α ≤ (n:ℝ) ^ highLam e p) (hs₂ : 6 ≤ (n:ℝ) ^ highLam e p)
    (hs₃ : 64 * (log n + 1) < (n:ℝ) ^ highLam e p)
    (hs₄ : 1 / κ ≤ (n:ℝ) ^ highLam e p)
    (hs₅ : 16 / (α / 64) ^ (⌊3 / highLam e p⌋₊ + 1) ≤ (n:ℝ) ^ highLam e p)
    -- size conditions of the lists
    (hsp : 800 / α ≤ (n:ℝ) ^ ((p - 2) / 2)) (h10 : 10 ≤ (n:ℝ) ^ (e / 2))
    (hl : 3200 * log n <
      powerBudget n (min (diffuseMargin hd p ξ / 8) (ρ / 8)) * log 2) :
    False := by
  set δ := diffuseMargin hd p ξ with hδ_def
  have hδ0 : 0 < δ := diffuseMargin_pos (ha.trans hah) hhp hξ
  have hδ1 : δ ≤ 1 / 128 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδp : δ ≤ (p - hd) / 128 := (min_le_right _ _).trans (min_le_left _ _)
  have hp2 : 0 < p - 2 := by linarith
  have hρ := c.positive
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn1' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := by linarith
  -- the band at h = 2 + e and the loss exponent a_L
  have bh : q.Band A ρ p (e / 2) (2 + e) :=
    c.band_of hn1 h80 hε₀ (e / 2) (2 + e) (by linarith) (by linarith) (by linarith)
  set d := A.activeLoss q.B (powerBudget n (2 + e)) with hd_def
  have hdlow := bh.lower
  have hdupp := bh.upper
  have hd0 : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hdlow
  set aL := Real.log d / Real.log n with haL
  have hnaL : (n:ℝ) ^ aL = d := by
    rw [haL, Real.rpow_def_of_pos hn0, mul_div_cancel₀ _ (Real.log_pos hn1').ne',
      Real.exp_log hd0]
  have haL1 : ρ + e / 2 ≤ aL := by
    rw [← hnaL] at hdlow
    have := (Real.rpow_le_rpow_left_iff hn1').mp hdlow
    linarith
  have haL2 : aL ≤ 3 + 3 * e / 2 - p := by
    rw [← hnaL] at hdupp
    have := (Real.rpow_le_rpow_left_iff hn1').mp hdupp
    linarith
  -- the diffuse law at the single margin δ
  obtain ⟨G, st⟩ := diffuse_setup_at c hc hn2 h80 hε₀ ha hah hhp hξ hk hε₀d hεa F hF hs hα
    hdense hc2 hb₁ hb₂ hb₃ hx he4
  have law := law_at st hcount
  -- the calibration at ℓ = 3 - e/2 and the base at class exponent δ/2
  set x := min (δ / 8) (ρ / 8) with hx_def
  have hx0 : 0 < x := lt_min (by positivity) (by positivity)
  have hx1 : x ≤ δ / 8 := min_le_left _ _
  have hx2 : x ≤ ρ / 8 := min_le_right _ _
  have hY : α * n ≤ ((A.fullImage q.B).card : ℝ) := hdense
  have hbt : hd + 19 * δ ≤ 3 + 3 * e - aL := by linarith
  obtain ⟨X, Z, u', pw, cal⟩ := calibration_at (B := q.B) (w := w) (k := k) (m := m) (J := J)
    (γ := δ) (b := hd + 19 * δ) (t := 3 + 3 * e - aL) (ℓ := 3 - e / 2)
    (z := aL - 5 * e + e / 2) (s := e / 4) (α := α) hn1' law.toRoute hw hratio
    (by rw [show 3 - e / 2 - 2 * (e / 4) = 3 - e by ring]; exact hL) hα hY (by positivity)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hbt hm hJ hcJ
    hfloor hM hC hE
  have hbm : baseMargin δ (e / 4) (aL - 5 * e) (aL - 5 * e + e / 2) = e / 16 := by
    unfold baseMargin
    rw [show aL - 5 * e + e / 2 - (aL - 5 * e) = e / 2 by ring,
      min_eq_left (by linarith : e / 4 ≤ e / 2), min_eq_right (by linarith : e / 4 ≤ δ)]
    ring
  have base := base_at (z := aL - 5 * e) hn1 hδ0 hbt (by linarith) (lower_pos m k)
    (by positivity) law cal (by rw [hbm]; exact hr) hk3 hm5
  rw [hbm] at base
  -- the amplification to the list exponent a_L + e
  have hlow := amp_lower (β₀ := δ / 2) (g := aL + e) (p := p) (z₀ := aL - 5 * e) (z' := x)
    (t₀ := 3 + 3 * e - aL) (t := 3 + 2 * e - aL) (μ₀ := e / 16) (m₀ := e / 16)
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) hp3
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
    (le_min (by linarith) (by linarith))
    (by
      have h1 : 1 - max (δ / 2) (aL + e) = min (1 - δ / 2) (1 - (aL + e)) := by
        rw [← min_sub_sub_left]
      rw [h1]; exact le_min (by linarith) (by linarith))
    le_rfl
  obtain ⟨hA, hT, hLam⟩ := hlow
  have hlam : highLam e p ≤ ampLam (δ / 2) (aL + e) p (aL - 5 * e) x (3 + 3 * e - aL)
      (3 + 2 * e - aL) (e / 16) := by
    unfold highLam; linarith
  have hlamτ : highLam e p ≤ ampTau (δ / 2) (aL + e) p (aL - 5 * e) x := by
    unfold highLam; linarith
  have hlam0 : 0 < highLam e p := by unfold highLam; positivity
  have up : ∀ y : ℝ, highLam e p ≤ y → (n:ℝ) ^ highLam e p ≤ (n:ℝ) ^ y :=
    fun y hy => Real.rpow_le_rpow_of_exponent_le hn1 hy
  have hα64 : α / 64 ≤ 1 := by linarith
  have hkτ : ⌊3 / ampTau (δ / 2) (aL + e) p (aL - 5 * e) x⌋₊ + 1 ≤ ⌊3 / highLam e p⌋₊ + 1 := by
    apply Nat.add_le_add_right; apply Nat.floor_mono
    exact div_le_div_of_nonneg_left (by norm_num) hlam0 hlamτ
  have h128 : 128 / α ≤ (n:ℝ) ^ highLam e p := by
    have : 128 / α ≤ 3200 / α := by gcongr; norm_num
    exact this.trans hs₁
  -- the step exponent is at least min(ρ/4, (p-2)/162)/2, with no factor of e
  have hAe := ampA_lower (β₀ := δ / 2) (g := aL + e) (p := p) (z₀ := aL - 5 * e) (z' := x)
    (m₁ := ρ / 4) (c := 2 / 9) (by linarith) (by linarith) (by norm_num)
    (by norm_num) (by linarith) (by linarith)
  have hε₀A : ε₀ / 2 ≤ ampA (δ / 2) (aL + e) p (aL - 5 * e) x := by
    refine le_trans ?_ hAe
    have : ε₀ ≤ min (ρ / 4) (2 / 9 * (p - 2) / 36) :=
      le_min (by linarith) (by linarith)
    linarith
  have amp := amplify_at (q := q) (ρ := ρ) (ε₀ := ε₀ / 2) (α := α) (κ := κ) base hn2
    (c.band_of hn1 h80 hε₀) hε₀A
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by positivity) hα hdense hκ hcong
    (h128.trans (up _ hlam))
    (hs₂.trans (up _ hlam)) (hs₃.trans_le (up _ hlam)) (hs₄.trans (up _ hlam))
    (by
      refine le_trans ?_ (hs₅.trans (up _ hlam))
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_of_le_one (by positivity) hα64 hkτ)
  -- the lists and the pulse contradiction at h = 2 + e
  have hμ : highLam e p ≤ min (e / 16) (ampTau (δ / 2) (aL + e) p (aL - 5 * e) x) :=
    le_min (by unfold highLam; nlinarith) hlamτ
  have lists := to_lists_at amp hn0 hα hdense (hs₁.trans (up _ hμ))
  have h10e : 10 ≤ (n:ℝ) ^ e :=
    h10.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  apply no_lists_at (x := aL) (y := aL) (ε := x) hc hn1' bh
    (by rw [show 2 + e - (2 + e / 2) = e / 2 by ring]; exact h10) hα hdense
    hnaL.le hnaL.symm.le (by linarith)
    (hsp.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)))
    (by rw [show aL + (3 + 2 * e - aL) - (1 + (2 + e)) = e by ring]; linarith)
    (by rw [show aL + e - aL = e by ring]; linarith)
    hl lists

end Cerny.Effective.High
