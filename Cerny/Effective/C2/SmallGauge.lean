module

public import Cerny.Main
public import Cerny.Effective.C2.SmallOne
public import Cerny.Effective.C2.GaugeC2

/-!
# Few cheap returns above one threshold

`small_one` with `m = ⌊4/e⌋₊ + 1`, `J = ⌊2/lower m k⌋₊ + 1`, and all its size conditions
derived from `big 30000 s ≤ n`, where the scale `s` is at most the amplification exponent
`highLam e p = e(p-2)/9728`, at most `ε₀/4`, the density `α` and the class exponent `κ`, and
`k ≤ 2/s`. Every size condition reads `L ≤ n^β` with `β ≥ s` and `log L ≤ 10^5/s^2`.
-/

@[expose] public section

namespace Cerny.Effective.C2

open Cerny Cerny.Weight Cerny.Rowan Stat Real Cerny.Effective.Scale Cerny.Effective.High
  Cerny.Effective.Diffuse

universe u

/-- The calibration integer `m`. -/
noncomputable def smallM (e : ℝ) : ℕ := ⌊4 / e⌋₊ + 1

/-- The calibration integer `J`. -/
noncomputable def smallJ (e : ℝ) (k : ℕ) : ℕ := ⌊2 / lower (smallM e) k⌋₊ + 1

theorem log_le_self' {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

/-- Arithmetic of the calibration integers. -/
theorem smallMJ {e s : ℝ} {k : ℕ} (he : 0 < e) (hs : 0 < s) (hse : s ≤ e) (hk : 1 ≤ k)
    (hks : (k : ℝ) ≤ 2 / s) :
    1 < e / 4 * smallM e ∧ 1 ≤ smallJ e k ∧
      1 / (4 * (smallJ e k : ℝ)) ≤ lower (smallM e) k / 8 ∧
      (smallM e : ℝ) ≤ 4 * (1 / s) + 1 ∧ Real.log (1 / lower (smallM e) k) ≤ 6 * (1 / s) + 3 ∧
      Real.log (smallJ e k) ≤ 6 * (1 / s) + 6 ∧ 0 < lower (smallM e) k ∧ lower (smallM e) k ≤ 1 := by
  set m := smallM e
  set J := smallJ e k
  have hm4 : 4 / e < m := by simp only [m, smallM]; push_cast; exact Nat.lt_floor_add_one _
  have hks' : (k : ℝ) ≤ 2 * (1 / s) := by rw [mul_one_div]; exact hks
  have hmle : (m : ℝ) ≤ 4 * (1 / s) + 1 := by
    have h1 : (m : ℝ) ≤ 4 / e + 1 := by
      simp only [m, smallM]; push_cast; linarith [Nat.floor_le (by positivity : (0:ℝ) ≤ 4 / e)]
    have h2 : 4 / e ≤ 4 * (1 / s) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) hs hse
    linarith
  have hm : 1 < e / 4 * m := by
    rw [div_lt_iff₀ he] at hm4; linarith
  have hlow0 := lower_pos m k
  have hlow1 := lower_le m k
  have hJ2 : 2 / lower m k < J := by
    simp only [J, smallJ]; push_cast; exact Nat.lt_floor_add_one _
  have hJ1 : 1 ≤ J := by simp only [J, smallJ]; omega
  have hcJ : 1 / (4 * (J:ℝ)) ≤ lower m k / 8 := by
    rw [div_lt_iff₀ hlow0] at hJ2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hinvlow : 1 / lower m k = 2 ^ (m + 1) * ((k:ℝ) + 1) := by
    unfold lower; field_simp
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hk' := log_le_self' (show (0:ℝ) < k + 1 by positivity)
  have hloglow : Real.log (1 / lower m k) ≤ 6 * (1 / s) + 3 := by
    rw [hinvlow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hm0 : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
    have : ((m + 1 : ℕ) : ℝ) * Real.log 2 ≤ (m + 1 : ℕ) := by nlinarith
    push_cast at this ⊢
    linarith
  have hJle : (J : ℝ) ≤ 3 / lower m k := by
    have h1 : (J : ℝ) ≤ 2 / lower m k + 1 := by
      simp only [J, smallJ]; push_cast
      linarith [Nat.floor_le (by positivity : (0:ℝ) ≤ 2 / lower m k)]
    have h2 : (1 : ℝ) ≤ 1 / lower m k := by rw [le_div_iff₀ hlow0]; linarith
    have : 3 / lower m k = 2 / lower m k + 1 / lower m k := by ring
    linarith
  have hlogJ : Real.log J ≤ 6 * (1 / s) + 6 := by
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
    have h3 : Real.log 3 ≤ 3 := log_le_self' (by norm_num)
    calc Real.log J ≤ Real.log (3 / lower m k) := Real.log_le_log hJ0 hJle
      _ = Real.log 3 + Real.log (1 / lower m k) := by
          rw [show 3 / lower m k = 3 * (1 / lower m k) by ring,
            Real.log_mul (by norm_num) (by positivity)]
      _ ≤ 6 * (1 / s) + 6 := by linarith
  exact ⟨hm, hJ1, hcJ, hmle, hloglow, hlogJ, hlow0, hlow1⟩

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {q : Scale.Point ι}

set_option maxHeartbeats 1000000 in
/-- `small_one` above `big 30000 s`. -/
theorem small_gauge {ρ p ε₀ α κ ξ e s : ℝ} {k : ℕ}
    (c : ChartOne A q ρ p ε₀) (hc : A.StronglyConnected)
    (hα1 : α ≤ 1) (hdense : α * n ≤ A.rank q.B)
    (hκ1 : κ ≤ 1) (hcong : A.LargeCongruences κ)
    (hp3 : p ≤ 3) (hξ : 0 < ξ) (hk : 1 ≤ k)
    (F : Draw ι) (hF : ∀ j, (F.word j).length ≤ powerBudget n (2 + (p - 2) / 3))
    (hs : SparseLaw A F.law F.word (powerBudget n ξ) ((n:ℝ) ^ (-ξ)))
    (he : 0 < e) (heδ : e ≤ diffuseMargin (2 + 2 * (p - 2) / 3) p ξ / 24) (heρ : e ≤ ρ / 8)
    (hε₀e : ε₀ ≤ e)
    (hε₀d : ε₀ ≤ 48 * diffuseMargin (2 + 2 * (p - 2) / 3) p ξ) (hεa : ε₀ / 2 ≤ (p - 2) / 3)
    {w : List ι} (hw : A.PriceMinimizer ((n:ℝ) ^ (1 - (3 - e / 2))) w)
    (hratio : |((A.fullImage q.B).card : ℝ) / A.rank w - k| ≤ 1 / 10)
    (hL : (w.length : ℝ) ≤ (n:ℝ) ^ (3 - e))
    (hs0 : 0 < s) (hsl : s ≤ highLam e p) (hsε : s ≤ ε₀ / 4) (hsα : s ≤ α) (hsκ : s ≤ κ)
    (hks : (k : ℝ) ≤ 2 / s) (hn : big 30000 s ≤ n) :
    SmallAt A q.B (2 + (p - 2) / 3) (diffuseMargin (2 + 2 * (p - 2) / 3) p ξ) := by
  set δ := diffuseMargin (2 + 2 * (p - 2) / 3) p ξ with hδ_def
  have hε₀ : 0 < ε₀ := by linarith
  have hα : 0 < α := lt_of_lt_of_le hs0 hsα
  have hκ : 0 < κ := lt_of_lt_of_le hs0 hsκ
  have hp2 : 0 < p - 2 := by linarith
  have hp1 : p - 2 ≤ 1 := by linarith
  have hδ1 : δ ≤ 1 / 128 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he1 : e ≤ 1 := by linarith
  have hep : e * (p - 2) ≤ e := mul_le_of_le_one_right he.le hp1
  have hlame : highLam e p ≤ e / 9728 := by unfold highLam; linarith
  have hse : s ≤ e := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hsp2 : s ≤ (p - 2) / 9728 := by
    have : e * (p - 2) ≤ p - 2 := mul_le_of_le_one_left hp2.le he1
    unfold highLam at hsl; linarith
  have hsδ : s ≤ δ := by linarith
  obtain ⟨hm, hJ1, hcJ, hmle, hloglow, hlogJ, hlow0, hlow1⟩ := smallMJ he hs0 hse hk hks
  set m := smallM e
  set J := smallJ e k
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = 1 / s := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT_def, le_div_iff₀ hs0]; linarith
  rw [← hT_def] at hmle hloglow hlogJ
  have hse4 : s ≤ e / 16 := by linarith only [hsl, hlame, he]
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hTs : 100000 / s ^ 2 = 100000 * T ^ 2 := by rw [hT_def]; ring
  have up : ∀ (β L : ℝ), s ≤ β → 1 ≤ L → Real.log L ≤ 100000 * T ^ 2 → L ≤ (n:ℝ) ^ β :=
    fun β L hβ h1 h2 => pow_ge_of_big_exp (K := 30000) (C := 100000) (by norm_num)
      (by norm_num) hs0 hs1 hβ h1 (hTs ▸ h2) hn
  have uplog : ∀ (β M : ℝ), s ≤ β → 0 ≤ M → M ≤ 12801 → M * Real.log n ≤ (n:ℝ) ^ β := by
    intro β M hβ h0 h1
    refine log_le_of_big (K := 30000) (a := 12801) (c := 1) (by norm_num) (by norm_num)
      (by norm_num) hs0 hs1 (le_trans (by push_cast; exact div_le_self hs0.le (by norm_num)) hβ)
      h0 ?_ hn
    rw [pow_one]; push_cast
    calc M ≤ 12801 := h1
      _ ≤ 12801 / s := by rw [le_div_iff₀ hs0]; nlinarith
  have hconst : ∀ L : ℝ, 1 ≤ L → L ≤ 10000 → L ≤ (n:ℝ) ^ s := fun L h1 h2 =>
    up s L le_rfl h1 ((log_le_self' (by linarith)).trans (by nlinarith))
  have upc : ∀ β L : ℝ, s ≤ β → 1 ≤ L → L ≤ 10000 → L ≤ (n:ℝ) ^ β := by
    intro β L hβ h1 h2
    have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_exp (by positivity)) hn
    exact (hconst L h1 h2).trans (Real.rpow_le_rpow_of_exponent_le hn1 hβ)
  have hlogn : 1 ≤ Real.log n := by
    have hy := log_big hn
    have : (1 : ℝ) ≤ (30000 / s) := by rw [le_div_iff₀ hs0]; linarith only [hs1]
    push_cast at hy
    exact le_trans (one_le_pow₀ this) hy
  have hn2 : 2 ≤ n := by
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
    have h1 : Real.exp 1 ≤ n := by rw [← Real.exp_log hnpos]; exact Real.exp_le_exp.mpr hlogn
    have h2 := Real.add_one_le_exp (1 : ℝ)
    have : (2 : ℝ) ≤ n := by linarith only [h1, h2]
    exact_mod_cast this
  -- logarithms of the basic quantities
  have hT2 : 1 ≤ T ^ 2 := le_trans hT1 hTT
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hks' : (k : ℝ) ≤ 2 * T := by rw [hT_def, mul_one_div]; exact hks
  have hiα : 1 / α ≤ T := by rw [hT_def]; exact div_le_div_of_nonneg_left (by norm_num) hs0 hsα
  have hiκ : 1 / κ ≤ T := by rw [hT_def]; exact div_le_div_of_nonneg_left (by norm_num) hs0 hsκ
  have hα1' : 1 ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith only [hα1]
  have hκ1' : 1 ≤ 1 / κ := by rw [le_div_iff₀ hκ]; linarith only [hκ1]
  have hlα : Real.log (1 / α) ≤ T := (log_le_self' (by positivity)).trans hiα
  have hlκ : Real.log (1 / κ) ≤ T := (log_le_self' (by positivity)).trans hiκ
  have hJ1' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hil1 : 1 ≤ 1 / lower m k := by rw [le_div_iff₀ hlow0]; linarith only [hlow1]
  have hlk1 : Real.log ((k:ℝ) + 1) ≤ 2 * T + 1 :=
    (log_le_self' (by positivity)).trans (by linarith only [hks'])
  have hlk2 : Real.log ((k:ℝ) + 2) ≤ 2 * T + 2 :=
    (log_le_self' (by positivity)).trans (by linarith only [hks'])
  have hlogc : ∀ x : ℝ, 0 < x → Real.log x ≤ x := fun x hx => log_le_self' hx
  have hlmul : ∀ x y : ℝ, 0 < x → 0 < y → Real.log (x * y) = Real.log x + Real.log y :=
    fun x y hx hy => Real.log_mul hx.ne' hy.ne'
  -- c / α
  have hcα : ∀ cst : ℝ, 0 < cst → cst ≤ 10000 → ∀ β : ℝ, s ≤ β → 1 ≤ cst / α →
      cst / α ≤ (n:ℝ) ^ β := by
    intro cst hc0 hc1 β hβ h1
    refine up β _ hβ h1 ?_
    rw [div_eq_mul_one_div, hlmul _ _ hc0 (by positivity)]
    have := hlogc cst hc0
    linarith only [this, hlα, hc1, hT1, hTT, hT2]
  -- the size conditions
  have h80 : 80 ≤ (n:ℝ) ^ (ε₀ / 4) := upc _ 80 hsε (by norm_num) (by norm_num)
  have hc2 : 2 ≤ (n:ℝ) ^ ((p - 2) / 6) :=
    upc _ 2 (by linarith only [hsp2, hp2]) (by norm_num) (by norm_num)
  have hb₁ : (k:ℝ) ^ 2 ≤ (n:ℝ) ^ δ := by
    refine up δ _ hsδ (by nlinarith only [hk1]) ?_
    rw [Real.log_pow]; push_cast
    have := hlogc k (by linarith only [hk1])
    linarith only [this, hks', hT1, hTT, hT2]
  have hb₂ : 128 ≤ (n:ℝ) ^ δ := upc δ 128 hsδ (by norm_num) (by norm_num)
  have hb₃ : 128 * Real.log n ≤ (n:ℝ) ^ δ := uplog δ 128 hsδ (by norm_num) (by norm_num)
  have hx : 1 / α ≤ (n:ℝ) ^ δ :=
    up δ _ hsδ hα1' (by linarith only [hlα, hT1, hTT, hT2])
  have he4 : 4 ≤ (n:ℝ) ^ ((p - 2) / 3) :=
    upc _ 4 (by linarith only [hsp2, hp2]) (by norm_num) (by norm_num)
  have hfloor : 2 * ((m:ℝ) + 7) / α ≤ (n:ℝ) ^ (e / 4) := by
    have h1 : (1 : ℝ) ≤ 2 * ((m:ℝ) + 7) / α := by
      rw [le_div_iff₀ hα]; linarith only [hm0, hα1]
    refine up _ _ (by linarith only [hse4, he]) h1 ?_
    rw [div_eq_mul_one_div, hlmul _ _ (by positivity) (by positivity),
      hlmul _ _ (by norm_num) (by positivity)]
    have h2 := hlogc 2 (by norm_num)
    have h3 := hlogc ((m:ℝ) + 7) (by positivity)
    linarith only [h2, h3, hlα, hmle, hT1, hTT, hT2]
  have hM : (m:ℝ) + 4 ≤ (n:ℝ) ^ (e / 4) :=
    up _ _ (by linarith only [hse4, he]) (by linarith only [hm0])
      ((hlogc _ (by positivity)).trans (by linarith only [hmle, hT1, hTT, hT2]))
  have hpen : penalty k (radius J) = 2 * ((k:ℝ) + 1) ^ 2 + 8 * k * J := by
    unfold penalty radius; field_simp
  have hk1sq : (1 : ℝ) ≤ ((k:ℝ) + 1) ^ 2 := by nlinarith only [hk1]
  have hC : 14 * penalty k (radius J) ≤ (n:ℝ) ^ (e / 4) := by
    rw [hpen]
    have hkJ : (k:ℝ) * J ≤ ((k:ℝ) + 1) ^ 2 * J := by
      apply mul_le_mul_of_nonneg_right _ (by linarith only [hJ1']); nlinarith only [hk1]
    have hk2J : ((k:ℝ) + 1) ^ 2 ≤ ((k:ℝ) + 1) ^ 2 * J := by
      nlinarith only [hJ1', hk1sq]
    have hle : 14 * (2 * ((k:ℝ) + 1) ^ 2 + 8 * k * J) ≤ 140 * (((k:ℝ) + 1) ^ 2 * J) := by
      linarith only [hkJ, hk2J]
    refine le_trans hle (up _ _ (by linarith only [hse4, he]) ?_ ?_)
    · nlinarith only [hk1sq, hJ1']
    rw [hlmul _ _ (by norm_num) (by positivity), hlmul _ _ (by positivity) (by positivity),
      Real.log_pow]
    have h1 := hlogc 140 (by norm_num)
    push_cast
    linarith only [h1, hlk1, hlogJ, hT1, hTT, hT2]
  have hE : 32 * (J:ℝ) * (m + 4 : ℝ) ≤ (n:ℝ) ^ (e / 4) := by
    have h0 : (1 : ℝ) ≤ 32 * (J:ℝ) * (m + 4 : ℝ) := by nlinarith only [hJ1', hm0]
    refine up _ _ (by linarith only [hse4, he]) h0 ?_
    rw [hlmul _ _ (by positivity) (by positivity), hlmul _ _ (by norm_num) (by positivity)]
    have h1 := hlogc 32 (by norm_num)
    have h2 := hlogc ((m:ℝ) + 4) (by positivity)
    linarith only [h1, h2, hlogJ, hmle, hT1, hTT, hT2]
  have hr : 1 + 2 * (16 * (k + 1 : ℝ) / lower m k * (2 + k)) ≤ (n:ℝ) ^ (e / 16) := by
    set X := 1 / lower m k with hX
    have hk2 : (1 : ℝ) ≤ ((k:ℝ) + 2) ^ 2 := by nlinarith only [hk1]
    have hprod : (k + 1 : ℝ) * (2 + k) ≤ ((k:ℝ) + 2) ^ 2 := by nlinarith only [hk1]
    have hle : 1 + 2 * (16 * (k + 1 : ℝ) / lower m k * (2 + k)) ≤
        33 * (((k:ℝ) + 2) ^ 2 * X) := by
      rw [show 16 * (k + 1 : ℝ) / lower m k * (2 + k) = 16 * ((k + 1) * (2 + k)) * X by
        rw [hX]; ring]
      have h1 : ((k + 1 : ℝ) * (2 + k)) * X ≤ ((k:ℝ) + 2) ^ 2 * X :=
        mul_le_mul_of_nonneg_right hprod (by linarith only [hil1])
      have h2 : (1 : ℝ) ≤ ((k:ℝ) + 2) ^ 2 * X := by nlinarith only [hk2, hil1]
      linarith only [h1, h2]
    have h0 : (1 : ℝ) ≤ 33 * (((k:ℝ) + 2) ^ 2 * X) := by nlinarith only [hk2, hil1]
    refine le_trans hle (up _ _ (by linarith only [hse4, he]) h0 ?_)
    rw [hlmul _ _ (by norm_num) (by positivity), hlmul _ _ (by positivity) (by positivity),
      Real.log_pow]
    have h1 := hlogc 33 (by norm_num)
    push_cast
    linarith only [h1, hlk2, hloglow, hT1, hTT, hT2]
  have hk3 : 3 ≤ (n:ℝ) ^ (δ / 2) :=
    upc _ 3 (by linarith only [hse4, he, heδ]) (by norm_num) (by norm_num)
  have hm5 : 5 / lower m k ≤ (n:ℝ) ^ δ := by
    refine up δ _ hsδ (by rw [le_div_iff₀ hlow0]; linarith only [hlow1]) ?_
    rw [div_eq_mul_one_div, hlmul _ _ (by norm_num) (by positivity)]
    have h1 := hlogc 5 (by norm_num)
    linarith only [h1, hloglow, hT1, hTT, hT2]
  have hs₁ : 3200 / α ≤ (n:ℝ) ^ highLam e p :=
    hcα 3200 (by norm_num) (by norm_num) _ hsl (by rw [le_div_iff₀ hα]; linarith only [hα1])
  have hs₂ : 6 ≤ (n:ℝ) ^ highLam e p := upc _ 6 hsl (by norm_num) (by norm_num)
  have hs₃ : 64 * (Real.log n + 1) < (n:ℝ) ^ highLam e p := by
    have := uplog _ 129 hsl (by norm_num) (by norm_num)
    linarith only [this, hlogn]
  have hs₄ : 1 / κ ≤ (n:ℝ) ^ highLam e p :=
    up _ _ hsl hκ1' (by linarith only [hlκ, hT1, hTT, hT2])
  have hs₅ : 16 / (α / 64) ^ (⌊3 / highLam e p⌋₊ + 1) ≤ (n:ℝ) ^ highLam e p := by
    set N := ⌊3 / highLam e p⌋₊ + 1
    have hlam0 : 0 < highLam e p := lt_of_lt_of_le hs0 hsl
    have hN : (N : ℝ) ≤ 3 * T + 1 := by
      have h1 : (N : ℝ) ≤ 3 / highLam e p + 1 := by
        simp only [N]; push_cast
        linarith only [Nat.floor_le (by positivity : (0:ℝ) ≤ 3 / highLam e p)]
      have h2 : 3 / highLam e p ≤ 3 * T := by
        rw [hT_def, mul_one_div]; exact div_le_div_of_nonneg_left (by norm_num) hs0 hsl
      linarith only [h1, h2]
    have hα64 : α / 64 ≤ 1 := by linarith only [hα1]
    have hpow : 0 < (α / 64) ^ N := by positivity
    have hpow1 : (α / 64) ^ N ≤ 1 := pow_le_one₀ (by positivity) hα64
    refine up _ _ hsl (by rw [le_div_iff₀ hpow]; linarith only [hpow1]) ?_
    rw [div_eq_mul_one_div, hlmul _ _ (by norm_num) (by positivity), one_div, ← inv_pow,
      Real.log_pow, inv_div]
    have h1 := hlogc 16 (by norm_num)
    have h2 : Real.log (64 / α) ≤ 64 * T := by
      refine (hlogc _ (by positivity)).trans ?_
      rw [div_eq_mul_one_div]; linarith only [hiα]
    have h3 : (0 : ℝ) ≤ Real.log (64 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith only [hα1])
    have h4 : (N : ℝ) * Real.log (64 / α) ≤ (3 * T + 1) * (64 * T) :=
      mul_le_mul hN h2 h3 (by positivity)
    have h5 : (3 * T + 1) * (64 * T) = 192 * T ^ 2 + 64 * T := by ring
    linarith only [h1, h4, h5, hT1, hTT, hT2]
  have hsp : 800 / α ≤ (n:ℝ) ^ ((p - 2) / 2) :=
    hcα 800 (by norm_num) (by norm_num) _ (by linarith only [hsp2, hp2])
      (by rw [le_div_iff₀ hα]; linarith only [hα1])
  have h10 : 10 ≤ (n:ℝ) ^ (e / 2) := upc _ 10 (by linarith only [hse4, he]) (by norm_num) (by norm_num)
  have hl : 3200 * Real.log n <
      powerBudget n (min (δ / 8) (ρ / 8)) * Real.log 2 := by
    have hsx : s ≤ min (δ / 8) (ρ / 8) :=
      le_min (by linarith only [hse4, he, heδ]) (by linarith only [hse4, he, heρ])
    have h2x := upc _ 2 hsx (by norm_num) (by norm_num)
    have hfl := Four.floor_half h2x
    have hlog := uplog _ 12801 hsx (by norm_num) (by norm_num)
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2); norm_num at this ⊢
      linarith only [this]
    have hpb : (0 : ℝ) ≤ powerBudget n (min (δ / 8) (ρ / 8)) := Nat.cast_nonneg _
    have h3 : (powerBudget n (min (δ / 8) (ρ / 8)) : ℝ) * (1 / 2) ≤
        powerBudget n (min (δ / 8) (ρ / 8)) * Real.log 2 := mul_le_mul_of_nonneg_left hl2 hpb
    linarith only [hfl, hlog, h3, hlogn]
  exact small_one c hc hn2 h80 hε₀ hα hα1 hdense hκ hcong hp3 hξ hk F hF hs he heδ heρ hε₀e
    hε₀d hεa hw hratio hL hm hJ1 hcJ hc2 hb₁ hb₂ hb₃ hx he4 hfloor hM hC hE hr hk3 hm5 hs₁ hs₂
    hs₃ hs₄ hs₅ hsp h10 hl

end Cerny.Effective.C2
