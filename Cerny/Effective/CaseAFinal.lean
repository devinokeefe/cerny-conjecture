module

public import Cerny.Effective.Assembly
public import Cerny.Effective.Cascade

/-!
# Case A at one size: the cascade

`caseA_exclusion` runs the Case A steps at one size in the order of the parameter
cascade:

1. the first-window ratio `c`, polynomial in `ζ`, and one base scale `σ = δ · expo K_B ζ`;
   every exponent used below is at least `σ^M` for one absolute `M`, and the tolerance
   `tol` is a power of the selector scale;
2. the windows at the drop margin `δ' = min δ (ρ/32)`, `ρ` the chart gain;
3. the last window at `g₁` (for the count step), the first chart at `ε₀ = e₁`, and the count
   step `small_at`;
4. the pair choice, the mixer and the chart below `n^2`;
5. the last window at `g₂ ≤ ξ`, the selector, and the large support;
6. the preparation, the ordered count, the early loss and the exclusion at `ζ_M = ξ/1000`.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny

universe u

set_option maxHeartbeats 4000000 in
/-- Case A at one size: a strict record with a rank drop at margin `δ` does not exist above
the threshold `big K (δ * expo K ζ)`. -/
theorem caseA_exclusion :
    ∃ K : ℕ, 0 < K ∧ ∀ ζ δ : ℝ, 0 < ζ → ζ ≤ 1 / 4 → 0 < δ → δ ≤ 1 / 4 →
      ∀ n : ℕ, big K (δ * expo K ζ) ≤ n →
        ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
          A.StrictRecord ζ → ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold →
          ζ / 128 < A.rankR ⌊(n : ℝ) ^ (2 + δ)⌋₊ / n - A.rankR ⌊(n : ℝ) ^ (3 - δ / 2)⌋₊ / n →
            False := by
  obtain ⟨KW, hKW, hWd⟩ := windows_of_drop.{u}
  obtain ⟨KC, hKC, hCh⟩ := chart_at.{u}
  obtain ⟨KS, MS, hKS, hMS, hSm⟩ := small_at.{u}
  obtain ⟨Kch, hKch, hChp⟩ := cheap_at.{u}
  obtain ⟨KF, hKF, hFi⟩ := first_at.{u}
  obtain ⟨KLW, hKLW, hLW⟩ := last_window_at.{u}
  obtain ⟨Ksel, hKsel, hSel⟩ := selector_at.{u}
  obtain ⟨KLS, hKLS, hLS⟩ := large_support_at.{u}
  obtain ⟨KP, hKP, hPC⟩ := pair_choice_at.{u}
  obtain ⟨KO, hKO, hOrd⟩ := ordered_at.{u}
  obtain ⟨KE, hKE, hEL⟩ := early_loss_at.{u}
  obtain ⟨Kpr, hKpr, hPr⟩ := prepared_at.{u}
  obtain ⟨KX, hKX, hEx⟩ := exclude_at.{u}
  -- the indices of the lower bounds
  obtain ⟨KT, hKT⟩ : ∃ k : ℕ, k = KW + KC + Ksel + KLW + 100 := ⟨_, rfl⟩
  obtain ⟨iL, hiL⟩ : ∃ k : ℕ, k = (1 + KLW) * KLW := ⟨_, rfl⟩
  obtain ⟨iK, hiK⟩ : ∃ k : ℕ, k = (1 + Ksel) * Ksel := ⟨_, rfl⟩
  obtain ⟨iμ, hiμ⟩ : ∃ k : ℕ, k = (2 + MS) * MS + 384 := ⟨_, rfl⟩
  obtain ⟨iν, hiν⟩ : ∃ k : ℕ, k = iL + iL + iμ + 24 := ⟨_, rfl⟩
  obtain ⟨ic, hic⟩ : ∃ k : ℕ, k = iν + 64 := ⟨_, rfl⟩
  obtain ⟨KB, hKB⟩ : ∃ k : ℕ, k = 2 * KC + 16 * ic ^ 2 := ⟨_, rfl⟩
  obtain ⟨iw, hiw⟩ : ∃ k : ℕ, k = (33 + KW) * KW := ⟨_, rfl⟩
  obtain ⟨is, his⟩ : ∃ k : ℕ, k = (iw + iν) + (iw + iν) + 10000 := ⟨_, rfl⟩
  obtain ⟨iξ, hiξ⟩ : ∃ k : ℕ, k = (is + KF) * KF := ⟨_, rfl⟩
  obtain ⟨i2, hi2⟩ : ∃ k : ℕ, k = iL + iL + iK + iξ := ⟨_, rfl⟩
  obtain ⟨it, hit⟩ : ∃ k : ℕ, k = (i2 + KT) * KT := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ k : ℕ, k = 10000 * Kpr := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ k : ℕ, k = it + it + it + it + it + it + Q := ⟨_, rfl⟩
  obtain ⟨Ksum, hKsum⟩ : ∃ k : ℕ, k = KW + KC + KS + Kch + KF + KLW + Ksel + KLS + KP + KO + KE +
      Kpr + KX + 2 * (KF + KLS) + 2 * (KLW + KLS) + 2 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM, hQ]; omega
  have hKB1 : 1 ≤ KB := by rw [hKB]; omega
  have hKsum1 : 1 ≤ Ksum := by rw [hKsum]; omega
  have hKsM : 1 ≤ Ksum * M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨Ksum * M + KB, by omega, fun ζ δ hζ hζ4 hδ hδ4 n hn ι _ A hrec hrt hdrop => ?_⟩
  generalize hKf : Ksum * M + KB = Kf at hn
  have hζ1 : ζ ≤ 1 := by linarith
  have hζ2 : ζ ≤ 1 / 2 := by linarith
  -- the polynomial scales in `ζ`
  obtain ⟨lam, hlam⟩ : ∃ x : ℝ, x = (ζ / KLW) ^ KLW := ⟨_, rfl⟩
  obtain ⟨kap, hkap⟩ : ∃ x : ℝ, x = (ζ / Ksel) ^ Ksel := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ x : ℝ, x = (ζ * ζ / MS) ^ MS / 384 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = lam * lam * μ / 24 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = ν / 64 := ⟨_, rfl⟩
  have hgauge1 : ∀ {K : ℕ}, 1 ≤ K → ∀ {x : ℝ}, 0 < x → x ≤ 1 → (x / K) ^ K ≤ 1 := by
    intro K hK x hx hx1
    exact pow_le_one₀ (by positivity) ((div_le_one (by exact_mod_cast
      (show 0 < K by omega))).mpr (hx1.trans (by exact_mod_cast hK)))
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam1 : lam ≤ 1 := by rw [hlam]; exact hgauge1 hKLW hζ hζ1
  have hkap0 : 0 < kap := by rw [hkap]; positivity
  have hkap1 : kap ≤ 1 := by rw [hkap]; exact hgauge1 hKsel hζ hζ1
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμ1 : μ ≤ 1 / 384 := by
    rw [hμ]
    have := hgauge1 hMS (show 0 < ζ * ζ by positivity) (by nlinarith)
    linarith
  have hν0 : 0 < ν := by rw [hν]; positivity
  have hν1 : ν ≤ μ := by
    rw [hν]
    have : lam * lam ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_right this hμ0.le
    linarith
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c ≤ 1 / 2 := by rw [hc]; linarith
  -- `ζ`-power bounds and the levels bound for `c`
  have zlam : ζ ^ iL ≤ lam := by
    rw [hiL, hlam]; exact pow_ge_gauge hζ hζ2 hKLW (le_of_eq (pow_one ζ))
  have zkap : ζ ^ iK ≤ kap := by
    rw [hiK, hkap]; exact pow_ge_gauge hζ hζ2 hKsel (le_of_eq (pow_one ζ))
  have zμ : ζ ^ iμ ≤ μ := by
    rw [hiμ, hμ]
    have h' := pow_ge_div hζ hζ2 (K := 384) (by norm_num)
      (pow_ge_gauge hζ hζ2 hMS (le_of_eq (pow_two ζ)))
    have e : ((384 : ℕ) : ℝ) = 384 := by norm_num
    rw [e] at h'
    exact h'
  have zν : ζ ^ iν ≤ ν := by
    rw [hiν, hν]
    have h' := pow_ge_div hζ hζ2 (K := 24) (by norm_num)
      (pow_ge_mul hζ (pow_ge_mul hζ zlam zlam) zμ)
    have e : ((24 : ℕ) : ℝ) = 24 := by norm_num
    rw [e] at h'
    exact h'
  have zc : ζ ^ ic ≤ c := by
    rw [hic, hc]
    have h' := pow_ge_div hζ hζ2 (K := 64) (by norm_num) zν
    have e : ((64 : ℕ) : ℝ) = 64 := by norm_num
    rw [e] at h'
    exact h'
  have hic1 : 1 ≤ ic := by rw [hic]; omega
  have hcL : expo (16 * ic ^ 2) ζ ≤ c ^ levels ζ := by
    apply pow_levels_ge hic1 hζ hζ1
    refine le_trans ?_ zc
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_self hζ.le (by exact_mod_cast hic1)
  -- the chart gain, the drop margin and the base scale
  obtain ⟨ρC, hρC⟩ : ∃ x : ℝ, x = expo KC ζ * expo KC ζ := ⟨_, rfl⟩
  have hρC0 : 0 < ρC := by rw [hρC]; exact mul_pos (expo_pos _ _) (expo_pos _ _)
  have hρC1 : ρC ≤ 1 := by
    rw [hρC]
    have := mul_le_mul (expo_le_one (K := KC) hζ) (expo_le_one (K := KC) hζ) (expo_pos _ _).le
      zero_le_one
    rwa [one_mul] at this
  obtain ⟨δ', hδ'⟩ : ∃ x : ℝ, x = min δ (ρC / 32) := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ']; exact lt_min hδ (by positivity)
  have hδ'δ : δ' ≤ δ := by rw [hδ']; exact min_le_left _ _
  have hδ'ρ : δ' ≤ ρC / 32 := by rw [hδ']; exact min_le_right _ _
  have hδ'4 : δ' ≤ 1 / 4 := hδ'δ.trans hδ4
  obtain ⟨σ, hσ⟩ : ∃ x : ℝ, x = δ * expo KB ζ := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact mul_pos hδ (expo_pos _ _)
  have heB : expo KB ζ ≤ ζ := C2.expo_le_self hKB1 hζ
  have hσζ : σ ≤ ζ := by
    rw [hσ]; nlinarith [expo_pos KB ζ]
  have hσ2 : σ ≤ 1 / 2 := by linarith
  have hσ1 : σ ≤ 1 := by linarith
  have hσpow : ∀ {m : ℕ} {x : ℝ}, ζ ^ m ≤ x → σ ^ m ≤ x := fun h =>
    (pow_le_pow_left₀ hσ0.le hσζ _).trans h
  -- `δ' c^L ≥ σ/32`
  have hδc : σ / 32 ≤ δ' * c ^ levels ζ := by
    have h1 : δ * ρC / 32 ≤ δ' := by
      rw [hδ']
      apply le_min
      · have : δ * ρC ≤ δ * 1 := mul_le_mul_of_nonneg_left hρC1 hδ.le
        linarith
      · have : δ * ρC ≤ 1 * ρC := mul_le_mul_of_nonneg_right (by linarith) hρC0.le
        linarith
    have h2 : expo KB ζ = ρC * expo (16 * ic ^ 2) ζ := by
      rw [hρC, hKB, expo_mul, expo_mul]
      congr 1
      ring
    calc σ / 32 = δ * ρC / 32 * expo (16 * ic ^ 2) ζ := by rw [hσ, h2]; ring
      _ ≤ δ' * c ^ levels ζ :=
        mul_le_mul h1 hcL (expo_pos _ _).le hδ'0.le
  have sδc : σ ^ 33 ≤ δ' * c ^ levels ζ := by
    have h := pow_ge_div hσ0 hσ2 (m := 1) (K := 32) (x := σ) (by norm_num) (le_of_eq (pow_one σ))
    rw [show (1 + 32 : ℕ) = 33 from rfl] at h
    refine h.trans ?_
    have e : ((32 : ℕ) : ℝ) = 32 := by norm_num
    rw [e]; exact hδc
  -- the window width bound `w₁`, the global scale `s`, and the derived scales
  obtain ⟨w₁, hw₁⟩ : ∃ x : ℝ, x = (δ' * c ^ levels ζ / KW) ^ KW := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ x : ℝ, x = (w₁ * ν) * (w₁ * ν) / 10000 := ⟨_, rfl⟩
  obtain ⟨ξ₀, hξ₀⟩ : ∃ x : ℝ, x = (s / KF) ^ KF := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ x : ℝ, x = lam * lam * kap * ξ₀ := ⟨_, rfl⟩
  obtain ⟨tol, htol⟩ : ∃ x : ℝ, x = (s₂ / KT) ^ KT := ⟨_, rfl⟩
  obtain ⟨X₀, hX₀⟩ : ∃ x : ℝ, x = tol * tol * tol * tol * tol * tol / Q := ⟨_, rfl⟩
  have sw : σ ^ iw ≤ w₁ := by rw [hiw, hw₁]; exact pow_ge_gauge hσ0 hσ2 hKW sδc
  have ss : σ ^ is ≤ s := by
    rw [his, hs]
    have h := pow_ge_mul hσ0 sw (hσpow zν)
    have h' := pow_ge_div hσ0 hσ2 (K := 10000) (by norm_num) (pow_ge_mul hσ0 h h)
    have e : ((10000 : ℕ) : ℝ) = 10000 := by norm_num
    rw [e] at h'
    exact h'
  have sξ : σ ^ iξ ≤ ξ₀ := by rw [hiξ, hξ₀]; exact pow_ge_gauge hσ0 hσ2 hKF ss
  have s2 : σ ^ i2 ≤ s₂ := by
    rw [hi2, hs₂]
    exact pow_ge_mul hσ0 (pow_ge_mul hσ0 (pow_ge_mul hσ0 (hσpow zlam) (hσpow zlam))
      (hσpow zkap)) sξ
  have hKT1 : 1 ≤ KT := by rw [hKT]; omega
  have st : σ ^ it ≤ tol := by rw [hit, htol]; exact pow_ge_gauge hσ0 hσ2 hKT1 s2
  have hQ1 : 1 ≤ Q := by rw [hQ]; omega
  have sX : σ ^ M ≤ X₀ := by
    rw [hM, hX₀]
    exact pow_ge_div hσ0 hσ2 hQ1 (pow_ge_mul hσ0 (pow_ge_mul hσ0 (pow_ge_mul hσ0
      (pow_ge_mul hσ0 (pow_ge_mul hσ0 st st) st) st) st) st)
  -- the threshold transfer
  have hσf : δ * expo Kf ζ ≤ σ := by
    rw [hσ]
    exact mul_le_mul_of_nonneg_left (expo_anti (by omega) hζ) hδ.le
  have hX0 : 0 < X₀ := (pow_pos hσ0 M).trans_le sX
  have hbig : ∀ (K' : ℕ) (x : ℝ), 1 ≤ K' → K' ≤ Ksum → X₀ ≤ x → x ≤ 1 → big K' x ≤ n := by
    intro K' x hK' hK's hx hx1
    refine (big_le_big hK' le_rfl hX0 hx hx1).trans ?_
    refine (big_le_of_pow_ge hK' hM1 hσ0 hσ1 sX).trans ?_
    refine (big_le_big (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
      ?_ (mul_pos hδ (expo_pos _ _)) hσf hσ1).trans hn
    calc K' * M ≤ Ksum * M := Nat.mul_le_mul_right M hK's
      _ ≤ Kf := by omega
  -- order facts between the scales
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_exp (pow_nonneg (div_nonneg (Nat.cast_nonneg _)
    (mul_pos hδ (expo_pos _ _)).le) _)) hn
  have hgle : ∀ {K : ℕ}, 1 ≤ K → ∀ {y : ℝ}, 0 ≤ y → y ≤ 1 → (y / K) ^ K ≤ y / K := by
    intro K hK y hy hy1
    exact pow_le_of_le_one (by positivity) ((div_le_one (by exact_mod_cast
      (show 0 < K by omega))).mpr (hy1.trans (by exact_mod_cast hK))) (by omega)
  have hdivle : ∀ {K : ℕ}, 1 ≤ K → ∀ {y : ℝ}, 0 ≤ y → y / K ≤ y := fun hK _ hy =>
    div_le_self hy (by exact_mod_cast hK)
  have hganti : ∀ {K K' : ℕ}, 1 ≤ K → K ≤ K' → ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 →
      (x / K') ^ K' ≤ (y / K) ^ K := by
    intro K K' hK hKK x y hx hxy hy1
    have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hK'1 : (1 : ℝ) ≤ K' := by exact_mod_cast (show 1 ≤ K' by omega)
    have hb : x / K' ≤ y / K := div_le_div₀ (hx.trans hxy) hxy hK0 (by exact_mod_cast hKK)
    calc (x / K') ^ K' ≤ (x / K') ^ K :=
          pow_le_pow_of_le_one (by positivity) ((div_le_one (by linarith only [hK'1])).mpr
            (by linarith only [hK'1, hxy, hy1])) hKK
      _ ≤ (y / K) ^ K := pow_le_pow_left₀ (by positivity) hb K
  have hcL1 : c ^ levels ζ ≤ 1 := pow_le_one₀ hc0.le (by linarith only [hc1])
  have hδc0 : 0 < δ' * c ^ levels ζ := mul_pos hδ'0 (pow_pos hc0 _)
  have hδc1 : δ' * c ^ levels ζ ≤ 1 / 4 := by
    have := mul_le_mul hδ'4 hcL1 (pow_pos hc0 _).le (by norm_num)
    linarith only [this]
  have hw₁0 : 0 < w₁ := by rw [hw₁]; positivity
  have hw₁δ : w₁ ≤ δ' * c ^ levels ζ := by
    rw [hw₁]
    exact (hgle hKW hδc0.le (by linarith only [hδc1])).trans (hdivle hKW hδc0.le)
  have hw₁1 : w₁ ≤ 1 := by linarith only [hw₁δ, hδc1]
  have hν1' : ν ≤ 1 := by linarith only [hν1, hμ1]
  have hwν0 : 0 < w₁ * ν := mul_pos hw₁0 hν0
  have hwν1 : w₁ * ν ≤ 1 := mul_le_one_of hw₁0.le hw₁1 hν0.le hν1'
  have hs0 : 0 < s := by rw [hs]; positivity
  have hswν : s ≤ w₁ * ν / 10000 := by
    rw [hs]
    have := mul_le_mul_of_nonneg_left hwν1 hwν0.le
    linarith only [this]
  have hs1 : s ≤ 1 := by linarith only [hswν, hwν1]
  have hlamζ : lam ≤ ζ := by
    rw [hlam]; exact (hgle hKLW hζ.le hζ1).trans (hdivle hKLW hζ.le)
  have hνlam : ν ≤ lam := by
    rw [hν]
    have h1 : lam * μ ≤ 1 := mul_le_one_of hlam0.le hlam1 hμ0.le (by linarith only [hμ1])
    have h2 : lam * lam * μ = lam * (lam * μ) := by ring
    rw [h2]
    have := mul_le_of_le_one_right hlam0.le h1
    linarith only [this, hlam0]
  have hwνν : w₁ * ν ≤ ν := mul_le_of_le_one_left hν0.le hw₁1
  have hsζ : s ≤ ζ := by linarith only [hswν, hwνν, hνlam, hlamζ, hwν0]
  have hwνw : w₁ * ν ≤ w₁ := mul_le_of_le_one_right hw₁0.le hν1'
  have hξ₀0 : 0 < ξ₀ := by rw [hξ₀]; positivity
  have hξ₀s : ξ₀ ≤ s := by rw [hξ₀]; exact (hgle hKF hs0.le hs1).trans (hdivle hKF hs0.le)
  have hs₂0 : 0 < s₂ := by rw [hs₂]; positivity
  have hs₂ξ : s₂ ≤ ξ₀ := by
    rw [hs₂]
    have h1 : lam * lam * kap ≤ 1 :=
      mul_le_one_of (mul_nonneg hlam0.le hlam0.le) (mul_le_one_of hlam0.le hlam1 hlam0.le hlam1)
        hkap0.le hkap1
    exact mul_le_of_le_one_left hξ₀0.le h1
  have hs₂1 : s₂ ≤ 1 := by linarith only [hs₂ξ, hξ₀s, hs1]
  have htol0 : 0 < tol := by rw [htol]; positivity
  have hKT100 : (100 : ℝ) ≤ KT := by
    have : 100 ≤ KT := by rw [hKT]; omega
    exact_mod_cast this
  have htols₂ : tol ≤ s₂ / 100 := by
    rw [htol]
    refine (hgle hKT1 hs₂0.le hs₂1).trans ?_
    exact div_le_div_of_nonneg_left hs₂0.le (by norm_num) hKT100
  have htol1 : tol ≤ 1 / 100 := by linarith only [htols₂, hs₂1]
  have htols : tol ≤ s := by linarith only [htols₂, hs₂ξ, hξ₀s, hs₂0]
  have htolξ : tol ≤ ξ₀ / 100 := by linarith only [htols₂, hs₂ξ]
  have hs₂ζ : s₂ ≤ ζ := by linarith only [hs₂ξ, hξ₀s, hsζ]
  have htolζ : tol ≤ ζ / 100 := by linarith only [htols₂, hs₂ζ]
  have htolK : ∀ {K : ℕ}, 1 ≤ K → K ≤ KT → tol ≤ (ζ / K) ^ K := fun hK hKK => by
    rw [htol]; exact hganti hK hKK hs₂0.le hs₂ζ hζ1
  have htolW := htolK hKW (by rw [hKT]; omega)
  have htolC := htolK hKC (by rw [hKT]; omega)
  have htolLW := htolK hKLW (by rw [hKT]; omega)
  have htolsel : tol ≤ (s₂ / Ksel) ^ Ksel := by
    rw [htol]; exact hganti hKsel (by rw [hKT]; omega) hs₂0.le le_rfl hs₂1
  have htt1 : tol * tol ≤ tol := mul_le_of_le_one_right htol0.le (by linarith only [htol1])
  have httt : tol * tol * tol ≤ tol := three_le_one htol0.le (by linarith only [htol1])
  have htt3 : tol * tol * tol ≤ tol * tol :=
    mul_le_of_le_one_right (mul_nonneg htol0.le htol0.le) (by linarith only [htol1])
  have hX3 : ∀ x : ℝ, tol * tol * tol ≤ x → X₀ ≤ x := by
    intro x hx
    rw [hX₀]
    have hQ0 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
    calc tol * tol * tol * tol * tol * tol / Q ≤ tol * tol * tol * tol * tol * tol :=
          div_le_self (by positivity) hQ0
      _ ≤ x := (six_le_three htol0.le (by linarith only [htol1])).trans hx
  have hX1 : ∀ x : ℝ, tol ≤ x → X₀ ≤ x := fun x hx => hX3 x (httt.trans hx)
  -- the drop at `δ'`
  have hdrop' : ζ / 128 < A.rankR ⌊(n : ℝ) ^ (2 + δ')⌋₊ / n -
      A.rankR ⌊(n : ℝ) ^ (3 - δ' / 2)⌋₊ / n := by
    have h1 : A.rankR ⌊(n : ℝ) ^ (2 + δ)⌋₊ ≤ A.rankR ⌊(n : ℝ) ^ (2 + δ')⌋₊ :=
      A.rankR_antitone (powerBudget_mono hn1 (by linarith only [hδ'δ]))
    have h2 : A.rankR ⌊(n : ℝ) ^ (3 - δ' / 2)⌋₊ ≤ A.rankR ⌊(n : ℝ) ^ (3 - δ / 2)⌋₊ :=
      A.rankR_antitone (powerBudget_mono hn1 (by linarith only [hδ'δ]))
    have h3 := div_le_div_of_nonneg_right h1 hn0.le
    have h4 := div_le_div_of_nonneg_right h2 hn0.le
    linarith only [h3, h4, hdrop]
  -- 2. the windows
  have hwin1 : X₀ ≤ tol * δ' * c ^ levels ζ := hX3 _ (by
    rw [show tol * δ' * c ^ levels ζ = tol * (δ' * c ^ levels ζ) by ring]
    have h1 : tol ≤ δ' * c ^ levels ζ := by
      linarith only [htols, hswν, hwνw, hw₁δ, hwν0]
    have := mul_le_mul_of_nonneg_left h1 htol0.le
    linarith only [this, htt3])
  have hwin2 : tol * δ' * c ^ levels ζ ≤ 1 := by
    rw [show tol * δ' * c ^ levels ζ = tol * (δ' * c ^ levels ζ) by ring]
    exact mul_le_one_of htol0.le (by linarith only [htol1]) hδc0.le (by linarith only [hδc1])
  obtain ⟨W, hWp1, -, hWw, -, -⟩ := hWd ζ δ' c tol hζ hζ4 hδ'0 hδ'4 hc0 hc1 htol0 htolW n
    (hbig KW _ hKW (by rw [hKsum]; omega) hwin1 hwin2) ι A hrec hrt hdrop'
  rw [← hw₁] at hWw
  have hpw : w₁ ≤ W.p₁ - W.p₀ := hWw.trans (min_le_left _ _)
  have hp2 : W.p₁ - 2 ≤ δ' := by linarith only [hWp1]
  have hpw' : W.p₁ - W.p₀ ≤ W.p₁ - 2 := by linarith only [W.two_lt]
  have hplo : w₁ ≤ W.p₁ - 2 := hpw.trans hpw'
  have hP0 : 0 < W.p₁ - 2 := hw₁0.trans_le hplo
  have hP4 : W.p₁ - 2 ≤ 1 / 4 := by linarith only [hp2, hδ'4]
  have hPρ : W.p₁ - 2 ≤ ρC / 32 := by linarith only [hp2, hδ'ρ]
  have hst : W.p₀ - 2 ≤ c * (W.p₁ - W.p₀) := W.start
  have hwid2 : W.p₁ - 2 ≤ 2 * (W.p₁ - W.p₀) := by
    have : c * (W.p₁ - W.p₀) ≤ W.p₁ - W.p₀ :=
      mul_le_of_le_one_left (by linarith only [W.first_lt]) (by linarith only [hc1])
    linarith only [this, hst]
  -- the count margin
  obtain ⟨sm, hsm⟩ : ∃ x : ℝ, x = smallMargin MS ζ W.p₁ := ⟨_, rfl⟩
  have hμ' : (ζ * ζ / MS) ^ MS = 384 * μ := by rw [hμ]; ring
  have hsmlo : (W.p₁ - 2) * μ ≤ sm := by
    rw [hsm]
    unfold smallMargin Cerny.Effective.Diffuse.diffuseMargin C2.sparseXiLin
    rw [hμ']
    have hPμ : (W.p₁ - 2) * μ ≤ (W.p₁ - 2) * (1 / 384) :=
      mul_le_mul_of_nonneg_left hμ1 hP0.le
    have hPμ0 : 0 ≤ (W.p₁ - 2) * μ := mul_nonneg hP0.le hμ0.le
    refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
    · linarith only [hPμ, hP0]
    · linarith only [hPμ, hP0]
    · linarith only [hPμ, hP4]
    · have e : (W.p₁ - 2) / 3 * (384 * μ) / 32 = 4 * ((W.p₁ - 2) * μ) := by ring
      rw [e]; linarith only [hPμ0]
  have hsmhi : sm ≤ (W.p₁ - 2) / 192 := by
    rw [hsm]
    unfold smallMargin Cerny.Effective.Diffuse.diffuseMargin
    have := min_le_left ((2 + 2 * (W.p₁ - 2) / 3 - 2) / 128) (min ((W.p₁ - (2 + 2 * (W.p₁ - 2) / 3))
      / 128) (min (1 / 128) (C2.sparseXiLin MS ζ W.p₁ / 32)))
    linarith only [this]
  have hsm0 : 0 < sm := lt_of_lt_of_le (mul_pos hP0 hμ0) hsmlo
  -- the gap of the first last window
  obtain ⟨g₁, hg₁⟩ : ∃ x : ℝ, x = min (sm / 24) (min (ρC / 8) lam) := ⟨_, rfl⟩
  have hg₁sm : g₁ ≤ sm / 24 := by rw [hg₁]; exact min_le_left _ _
  have hg₁ρ : g₁ ≤ ρC / 8 := by rw [hg₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hg₁lam : g₁ ≤ lam := by rw [hg₁]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hlμ1 : lam * μ ≤ 1 := mul_le_one_of hlam0.le hlam1 hμ0.le (by linarith only [hμ1])
  have hlμμ : lam * μ ≤ μ := mul_le_of_le_one_left hμ0.le hlam1
  have hg₁lo : (W.p₁ - 2) * (lam * μ / 24) ≤ g₁ := by
    have h1 : (W.p₁ - 2) * (lam * μ) ≤ (W.p₁ - 2) * μ := mul_le_mul_of_nonneg_left hlμμ hP0.le
    have h2 : (W.p₁ - 2) * (lam * μ) ≤ (W.p₁ - 2) * 1 := mul_le_mul_of_nonneg_left hlμ1 hP0.le
    have h3 : (W.p₁ - 2) * (lam * μ) ≤ 1 * lam := by
      have := mul_le_mul (show W.p₁ - 2 ≤ 1 by linarith only [hP4]) hlμμ (by positivity)
        zero_le_one
      have h4 : (W.p₁ - 2) * (lam * μ) = lam * ((W.p₁ - 2) * μ) := by ring
      have h5 : lam * ((W.p₁ - 2) * μ) ≤ lam * 1 := mul_le_mul_of_nonneg_left (by
        have := mul_le_mul (show W.p₁ - 2 ≤ 1 by linarith only [hP4])
          (show μ ≤ 1 by linarith only [hμ1]) hμ0.le zero_le_one
        linarith only [this]) hlam0.le
      linarith only [h4, h5]
    have e : (W.p₁ - 2) * (lam * μ / 24) = (W.p₁ - 2) * (lam * μ) / 24 := by ring
    rw [hg₁, e]
    refine le_min ?_ (le_min ?_ ?_)
    · exact (div_le_div_of_nonneg_right h1 (by norm_num)).trans
        (div_le_div_of_nonneg_right hsmlo (by norm_num))
    · have : (W.p₁ - 2) * (lam * μ) / 24 ≤ (W.p₁ - 2) * 1 / 24 :=
        div_le_div_of_nonneg_right h2 (by norm_num)
      linarith only [this, hPρ, hρC0]
    · have : (W.p₁ - 2) * (lam * μ) / 24 ≤ 1 * lam / 24 :=
        div_le_div_of_nonneg_right h3 (by norm_num)
      linarith only [this, hlam0]
  have hg₁0 : 0 < g₁ := lt_of_lt_of_le (by positivity) hg₁lo
  have hg₁W : g₁ ≤ W.p₁ - W.p₀ := by linarith only [hg₁sm, hsmhi, hwid2, hP0]
  -- the tolerance `τ` of the large support and the logarithmic size conditions
  obtain ⟨τ, hτ⟩ : ∃ x : ℝ, x = Real.exp (-((KLS : ℝ) / ξ₀) ^ KLS) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; exact Real.exp_pos _
  have hτ1 : τ ≤ 1 := by
    rw [hτ, Real.exp_le_one_iff, neg_nonpos]; positivity
  have hlogc : ∀ {K₁ : ℕ}, 1 ≤ K₁ → 2 * (K₁ + KLS) ≤ Ksum → ∀ {x : ℝ}, tol ≤ x →
      ((K₁ : ℝ) / x) ^ K₁ * Real.log (2 / τ) ≤ Real.log n := by
    intro K₁ hK₁ hKK x hx
    rw [hτ]
    exact log_cond hK₁ hKLS htol0 (by linarith only [htol1]) hx (by linarith only [htolξ, hξ₀0])
      (hbig _ tol (by omega) hKK (hX1 tol le_rfl) (by linarith only [htol1]))
  -- 3. the first last window, the first chart and the count step
  have htolg₁ : tol ≤ g₁ := by
    have : w₁ * ν ≤ (W.p₁ - 2) * (lam * μ / 24) := by
      rw [hν]
      have e : w₁ * (lam * lam * μ / 24) = lam * (w₁ * (lam * μ / 24)) := by ring
      rw [e]
      have h1 : w₁ * (lam * μ / 24) ≤ (W.p₁ - 2) * (lam * μ / 24) :=
        mul_le_mul_of_nonneg_right hplo (by positivity)
      have h2 : lam * (w₁ * (lam * μ / 24)) ≤ w₁ * (lam * μ / 24) :=
        mul_le_of_le_one_left (by positivity) hlam1
      linarith only [h1, h2]
    linarith only [this, hg₁lo, htols, hswν, hwν0]
  obtain ⟨-, -, -, e₁, k₁, wl, -, -, -, -, -, -, he₁lo, he₁hi, hwl, hk₁, hk₁', hratio, hwlen, -⟩ :=
    hLW ζ tol g₁ τ hζ hζ4 htol0 htolLW hg₁0 (by rw [← hlam]; exact hg₁lam) hτ0 hτ1 n
      (hbig KLW _ hKLW (by rw [hKsum]; omega) (hX3 _ (by
          have := mul_le_mul_of_nonneg_left htolg₁ htol0.le
          linarith only [this, htt3]))
        (mul_le_one_of htol0.le (by linarith only [htol1]) hg₁0.le
          (by linarith only [hg₁lam, hlam1])))
      (hlogc hKLW (by rw [hKsum]; omega) htolg₁) ι A hrec hrt W hg₁W
  rw [← hlam] at he₁lo
  have he₁0 : 0 < e₁ := lt_of_lt_of_le (mul_pos hlam0 hg₁0) he₁lo
  have he₁P : (W.p₁ - 2) * ν ≤ e₁ := by
    have : (W.p₁ - 2) * ν = lam * ((W.p₁ - 2) * (lam * μ / 24)) := by rw [hν]; ring
    rw [this]
    exact (mul_le_mul_of_nonneg_left hg₁lo hlam0.le).trans he₁lo
  have hwνe : w₁ * ν ≤ e₁ := (mul_le_mul_of_nonneg_right hplo hν0.le).trans he₁P
  have hs_e : s ≤ e₁ / 10000 := by linarith only [hswν, hwνe]
  have he₁g : e₁ ≤ g₁ := he₁hi
  have htolε : tol ≤ e₁ := by linarith only [htols, hs_e, he₁0]
  have he₁ρ : e₁ ≤ expo KC ζ * expo KC ζ := by rw [← hρC]; linarith only [he₁g, hg₁ρ, hρC0]
  have he₁W : e₁ ≤ W.p₁ - 2 := by linarith only [he₁g, hg₁sm, hsmhi, hP0]
  have hstart64 : 64 * (W.p₀ - 2) ≤ e₁ := by
    have h1 : c * (W.p₁ - W.p₀) ≤ c * (W.p₁ - 2) := mul_le_mul_of_nonneg_left hpw' hc0.le
    have h2₀ : 64 * c = ν := by rw [hc]; ring
    have h2 : 64 * (c * (W.p₁ - 2)) = (W.p₁ - 2) * ν := by rw [← h2₀]; ring
    linarith only [hst, h1, h2, he₁P]
  obtain ⟨ρ, hρ, ⟨C⟩⟩ := hCh ζ tol e₁ hζ hζ4 htol0 htolC he₁0 he₁ρ n
    (hbig KC e₁ hKC (by rw [hKsum]; omega) (hX1 _ htolε) (by linarith only [he₁W, hP4]))
    ι A hrec hrt W hstart64 he₁W
  rw [← hρC] at hρ
  obtain ⟨wT, hwT⟩ := A.exists_priceMinimizer (p := 4 / ζ / (n : ℝ) ^ 2) (by positivity)
  have hdT : ζ * (n : ℝ) ≤ A.rank wT := by
    have := B.price_image_rank hrec.sync hζ hrt hn0 hwT
    have h0 : 0 ≤ ζ * (n : ℝ) := by positivity
    linarith only [this, h0]
  have hshl : s ≤ Cerny.Effective.High.highLam e₁ W.p₁ := by
    unfold Cerny.Effective.High.highLam
    have h1 : w₁ * ν * (w₁ * ν) ≤ e₁ * (W.p₁ - 2) :=
      mul_le_mul hwνe (hwνw.trans hplo) hwν0.le he₁0.le
    have h2 : 0 ≤ e₁ * (W.p₁ - 2) := mul_nonneg he₁0.le hP0.le
    rw [hs]
    linarith only [h1, h2]
  have hsmall := hSm ζ s tol ρ W.p₁ e₁ e₁ (4 / ζ) hζ hζ4 (by linarith only [hP0])
    (by linarith only [hP4]) he₁0 (by rw [← hsm]; linarith only [he₁g, hg₁sm])
    (by linarith only [he₁g, hg₁ρ, hρ]) le_rfl (by rw [← hsm]; linarith only [he₁g, hg₁sm, hsm0])
    (by linarith only [he₁g, hg₁sm, hsmhi, hP0]) hs0 hshl (by linarith only [hs_e, he₁0]) hsζ
    (by rw [div_le_div_iff_of_pos_right hζ]; norm_num)
    n (hbig KS s hKS (by rw [hKsum]; omega) (hX1 s htols) hs1) ι A hrec wT hwT hdT W C k₁ wl
    hk₁ (hk₁'.trans (div_le_div_of_nonneg_left (by norm_num) hs0 hsζ)) hwl
    (hratio C.q.B C.density) hwlen
  rw [← hsm] at hsmall
  -- 4. the pair choice, the mixer and the chart below `n^2`
  obtain ⟨σc, hσc⟩ : ∃ x : ℝ, x = C2.cheapSigma sm := ⟨_, rfl⟩
  have hσc1 : σc ≤ 1 / 100 := by rw [hσc]; exact min_le_left _ _
  have hσcsm : σc ≤ sm / 80 := by rw [hσc]; exact min_le_right _ _
  have hwνsm : w₁ * ν ≤ sm := by
    have : w₁ * ν ≤ (W.p₁ - 2) * μ := mul_le_mul hplo hν1 hν0.le hP0.le
    linarith only [this, hsmlo]
  have hsσc : s ≤ σc := by
    rw [hσc]
    refine le_min (by linarith only [hswν, hwν1]) ?_
    linarith only [hswν, hwνsm, hsm0]
  have hBlen : ∀ {t : ℝ}, t ≤ 1 / 2 → (C.q.B.length : ℝ) ≤ (n : ℝ) ^ (3 - t) := by
    intro t ht
    have h1 : C.q.B.length ≤ C.q.H := C.one.good.duration
    have h2 : C.q.H ≤ powerBudget n (2 + e₁ / 4) := C.one.short
    calc (C.q.B.length : ℝ) ≤ (powerBudget n (2 + e₁ / 4) : ℝ) := by exact_mod_cast h1.trans h2
      _ ≤ (n : ℝ) ^ (2 + e₁ / 4) := powerBudget_le _
      _ ≤ (n : ℝ) ^ (3 - t) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [ht, he₁W, hP4])
  have hpair := hPC ζ s σc hζ hζ4 hs0 hsζ hsσc n (hbig KP s hKP (by rw [hKsum]; omega)
    (hX1 s htols) hs1) ι A hrec hrt C.q.B (hBlen (by linarith only [hs1, hswν, hwν1]))
  rw [hσc] at hpair
  have hmix := hChp s sm ζ (2 + (W.p₁ - 2) / 3) hs0 (by linarith only [hswν, hwνsm, hwν0])
    hsζ (by linarith only [hsmhi, hP4]) hζ1 (by linarith only [hP0]) n
    (hbig Kch s hKch (by rw [hKsum]; omega) (hX1 s htols) hs1) ι A
    hrec.connected C.q.B hsmall C.dense hpair
  rw [← hσc] at hmix
  have hstol : tol * tol * tol ≤ s * tol := by
    have := mul_le_mul_of_nonneg_right htols htol0.le
    linarith only [this, htt3]
  obtain ⟨x, ξ, f, hξ₀ξ, hξ4, htξ, -, hco⟩ := hFi ζ s tol (2 - σc) τ hζ hζ4 hs0 hsζ htol0 htols
    (by linarith only [hσc1]) (by linarith only [hsσc]) hτ0 hτ1 n
    (hbig KF _ hKF (by rw [hKsum]; omega) (hX3 _ hstol)
      (mul_le_one_of hs0.le hs1 htol0.le (by linarith only [htol1])))
    (hlogc hKF (by rw [hKsum]; omega) htols) ι A hrec hrt hmix
  rw [← hξ₀] at hξ₀ξ
  have hξσ : 40 * ξ < σc := by linarith only [htξ]
  have hξ0 : 0 < ξ := hξ₀0.trans_le hξ₀ξ
  have hξsm : ξ ≤ sm / 3200 := by linarith only [hξσ, hσcsm]
  -- 5. the second last window, the selector and the large support
  obtain ⟨g₂, hg₂⟩ : ∃ x : ℝ, x = min ξ (min lam kap) := ⟨_, rfl⟩
  have hg₂ξ : g₂ ≤ ξ := by rw [hg₂]; exact min_le_left _ _
  have hg₂lam : g₂ ≤ lam := by rw [hg₂]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hg₂kap : g₂ ≤ kap := by rw [hg₂]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hlk1 : lam * kap ≤ 1 := mul_le_one_of hlam0.le hlam1 hkap0.le hkap1
  have hξ₀1 : ξ₀ ≤ 1 := by linarith only [hξ₀s, hs1]
  have hg₂lo : ξ₀ * lam * kap ≤ g₂ := by
    rw [hg₂]
    refine le_min ?_ (le_min ?_ ?_)
    · have : ξ₀ * lam * kap ≤ ξ₀ := by
        rw [mul_assoc]; exact mul_le_of_le_one_right hξ₀0.le hlk1
      linarith only [this, hξ₀ξ]
    · have h1 : ξ₀ * kap ≤ 1 := mul_le_one_of hξ₀0.le hξ₀1 hkap0.le hkap1
      have e : ξ₀ * lam * kap = lam * (ξ₀ * kap) := by ring
      rw [e]; exact mul_le_of_le_one_right hlam0.le h1
    · have h1 : ξ₀ * lam ≤ 1 := mul_le_one_of hξ₀0.le hξ₀1 hlam0.le hlam1
      exact mul_le_of_le_one_left hkap0.le h1
  have hs₂g : s₂ ≤ lam * g₂ := by
    have e : s₂ = lam * (ξ₀ * lam * kap) := by rw [hs₂]; ring
    rw [e]; exact mul_le_mul_of_nonneg_left hg₂lo hlam0.le
  have hg₂0 : 0 < g₂ := lt_of_lt_of_le (mul_pos (mul_pos hξ₀0 hlam0) hkap0) hg₂lo
  have hs₂g' : s₂ ≤ g₂ := hs₂g.trans (mul_le_of_le_one_left hg₂0.le hlam1)
  have htolg₂ : tol ≤ g₂ := by linarith only [htols₂, hs₂g', hs₂0]
  have hg₂W : g₂ ≤ W.p₁ - W.p₀ := by linarith only [hg₂ξ, hξsm, hsmhi, hwid2, hP0]
  obtain ⟨q₀, q₁, z, e₂, -, w₂, hq0, hq01, hq13, hqfin, hqw, hqflat, he₂lo, he₂hi, hw₂, -, -, -, -,
      hw₂τ⟩ :=
    hLW ζ tol g₂ τ hζ hζ4 htol0 htolLW hg₂0 (by rw [← hlam]; exact hg₂lam) hτ0 hτ1 n
      (hbig KLW _ hKLW (by rw [hKsum]; omega) (hX3 _ (by
          have := mul_le_mul_of_nonneg_left htolg₂ htol0.le
          linarith only [this, htt3]))
        (mul_le_one_of htol0.le (by linarith only [htol1]) hg₂0.le
          (by linarith only [hg₂lam, hlam1])))
      (hlogc hKLW (by rw [hKsum]; omega) htolg₂) ι A hrec hrt W hg₂W
  rw [← hlam] at hqw he₂lo
  obtain ⟨Kt, hKt⟩ : ∃ k : ℕ, k = ⌈8 / ζ⌉₊ := ⟨_, rfl⟩
  have hKt8 : 8 / ζ ≤ Kt := by rw [hKt]; exact Nat.le_ceil _
  have hiζ : (1 : ℝ) ≤ 1 / ζ := by rw [le_div_iff₀ hζ]; linarith only [hζ1]
  have hKt9 : (Kt : ℝ) ≤ 9 / ζ := by
    rw [hKt]
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 / ζ by positivity)
    have e : 9 / ζ = 8 / ζ + 1 / ζ := by ring
    linarith only [h1, e, hiζ]
  have hKt1r : (1 : ℝ) ≤ Kt := le_trans (by
    have : (8 : ℝ) ≤ 8 / ζ := by rw [le_div_iff₀ hζ]; linarith only [hζ1]
    linarith only [this]) hKt8
  have hKt1 : 1 ≤ Kt := by exact_mod_cast hKt1r
  have hKt0 : (0 : ℝ) < Kt := by linarith only [hKt1r]
  have hsel1 : X₀ ≤ tol * s₂ / Kt := hX3 _ (by
    rw [le_div_iff₀ hKt0]
    have h1 : tol * tol * tol * Kt ≤ tol * tol * tol * (9 / ζ) :=
      mul_le_mul_of_nonneg_left hKt9 (by positivity)
    have h3 : 9 * tol / ζ ≤ 1 := by rw [div_le_one hζ]; linarith only [htolζ, hζ]
    have h4 : tol * (9 * tol / ζ) ≤ s₂ := by
      have := mul_le_of_le_one_right htol0.le h3
      linarith only [this, htols₂, hs₂0]
    have h2 : tol * tol * tol * (9 / ζ) = tol * (tol * (9 * tol / ζ)) := by ring
    have h5 : tol * (tol * (9 * tol / ζ)) ≤ tol * s₂ := mul_le_mul_of_nonneg_left h4 htol0.le
    linarith only [h1, h2, h5])
  have hsel2 : tol * s₂ / Kt ≤ 1 := by
    rw [div_le_one hKt0]
    have := mul_le_one_of htol0.le (by linarith only [htol1]) hs₂0.le hs₂1
    linarith only [this, hKt1r]
  obtain ⟨θ, hθ, ⟨S⟩⟩ := hSel ζ s₂ tol hζ hζ4 hs₂0 (by linarith only [hs₂ζ, hζ4]) htol0 htolsel
    Kt hKt1 n (hbig Ksel _ hKsel (by rw [hKsum]; omega) hsel1 hsel2)
    ι A hrec hrt q₀ q₁ z (1 / 8) hq01 hq13 (by linarith only [hqfin]) le_rfl
    (by rw [← hkap]; linarith only [hq0, hg₂kap]) (hs₂g.trans hqw) hqflat
  have hKt8' : 8 ≤ ζ * Kt := by
    have := mul_le_mul_of_nonneg_left hKt8 hζ.le
    rwa [mul_div_cancel₀ _ hζ.ne'] at this
  have hp₂1 : 1 / (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 - (3 - e₂ / 2)) := by
    have e₂0 : 0 ≤ e₂ := le_trans (mul_pos hlam0 hg₂0).le he₂lo
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith only [e₂0])
  have hp₂2 : (n : ℝ) ^ (1 - (3 - e₂ / 2)) * (n : ℝ) ^ (2 - ξ / 2) ≤ 1 := by
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith only [he₂hi, hg₂ξ])
  have hls := hLS ζ ξ₀ tol x ξ τ θ hζ hζ4 hξ₀0 (by linarith only [hξ₀s, hsζ]) hξ₀ξ hξ4 hτ0
    (le_of_eq hτ) n (hbig KLS ξ₀ hKLS (by rw [hKsum]; omega) (hX1 _ (by linarith only [htolξ,
      hξ₀0])) hξ₀1) ι A hrec hrt f S hKt8' ⟨_, w₂, hw₂, hp₂1, hp₂2, hw₂τ⟩
  -- 6. the preparation, the ordered count, the early loss and the exclusion
  obtain ⟨ζM, hζM⟩ : ∃ x : ℝ, x = ξ / 1000 := ⟨_, rfl⟩
  have hζM0 : 0 < ζM := by rw [hζM]; positivity
  have hζMtt : tol * tol ≤ ζM := by
    rw [hζM]
    have : tol * tol ≤ tol / 10 := by
      have := mul_le_mul_of_nonneg_left htol1 htol0.le
      linarith only [this, htol0]
    linarith only [this, htolξ, hξ₀ξ]
  have hζM1 : ζM ≤ 1 := by rw [hζM]; linarith only [hξ4]
  -- the live density of the selector on the chart below `n^2`
  have hlive : ζ * (n : ℝ) ≤ (A.act (A.fullImage f.a) S.D).card := by
    rw [← A.fullImage_append]
    apply rank_floor A hrec.sync hζ hrt
    obtain ⟨θ', hθ'⟩ : ∃ x : ℝ, x = min θ 1 := ⟨_, rfl⟩
    have hθ'θ : θ' ≤ θ := by rw [hθ']; exact min_le_left _ _
    have hθ'1 : θ' ≤ 1 := by rw [hθ']; exact min_le_right _ _
    have hθtol : tol ≤ θ := by
      refine le_trans ?_ hθ
      rw [htol]; exact hganti hKsel (by rw [hKT]; omega) hs₂0.le le_rfl hs₂1
    have hθ'tol : tol ≤ θ' := by rw [hθ']; exact le_min hθtol (by linarith only [htol1])
    have hθ'0 : 0 < θ' := htol0.trans_le hθ'tol
    have hζ4' : (1 : ℝ) ≤ 4 / ζ := by rw [le_div_iff₀ hζ]; linarith only [hζ1]
    have hnθ : 4 / ζ ≤ (n : ℝ) ^ θ' := by
      apply le_rpow_of_big (K := 2) le_rfl hθ'0 hθ'1 hζ4'
      have e : θ' / (4 / ζ) = θ' * ζ / 4 := by field_simp
      rw [e]
      refine hbig 2 _ (by norm_num) (by rw [hKsum]; omega) (hX3 _ ?_) ?_
      · have h1 : tol * tol ≤ θ' * (ζ / 4) := mul_le_mul hθ'tol (by linarith only [htolζ, hζ])
          htol0.le hθ'0.le
        have h2 : θ' * ζ / 4 = θ' * (ζ / 4) := by ring
        linarith only [h1, h2, htt3]
      · have := mul_le_one_of hθ'0.le hθ'1 hζ.le hζ1
        linarith only [this, hθ'0, hζ]
    have hnθ' : (n : ℝ) ^ θ' ≤ n := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hθ'1
    have h4n : 4 ≤ ζ * n := by
      have := hnθ.trans hnθ'
      rwa [div_le_iff₀ hζ, mul_comm] at this
    have h1 : (f.a.length : ℝ) ≤ ζ * (n : ℝ) ^ 3 / 4 := by
      have ha : (f.a.length : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
        (by exact_mod_cast f.short : (f.a.length : ℝ) ≤ powerBudget n (2 - 20 * ξ)).trans
          ((powerBudget_le _).trans (Real.rpow_le_rpow_of_exponent_le hn1
            (by linarith only [hξ0])))
      rw [Real.rpow_two] at ha
      have h5 : (n : ℝ) ^ 2 * 4 ≤ (n : ℝ) ^ 2 * (ζ * n) :=
        mul_le_mul_of_nonneg_left h4n (by positivity)
      have e : (n : ℝ) ^ 2 * (ζ * n) = ζ * (n : ℝ) ^ 3 := by ring
      linarith only [ha, h5, e]
    have h2 : (S.D.length : ℝ) ≤ ζ * (n : ℝ) ^ 3 / 4 := by
      refine S.length.trans ?_
      have h3 : (n : ℝ) ^ (3 - θ) ≤ (n : ℝ) ^ (3 - θ') :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hθ'θ])
      refine h3.trans ?_
      have e : (n : ℝ) ^ (3 - θ') * (n : ℝ) ^ θ' = (n : ℝ) ^ 3 := by
        rw [← Real.rpow_add hn0]; norm_num
      have h6 : 0 ≤ (n : ℝ) ^ (3 - θ') := (Real.rpow_pos_of_pos hn0 _).le
      have h7 : (n : ℝ) ^ (3 - θ') * (4 / ζ) ≤ (n : ℝ) ^ 3 := by
        rw [← e]; exact mul_le_mul_of_nonneg_left hnθ h6
      rw [mul_div_assoc', div_le_iff₀ hζ] at h7
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      linarith only [h7]
    rw [List.length_append]
    push_cast
    linarith only [h1, h2]
  obtain ⟨Cpr, J, V, hC1, hCle, hprep⟩ := hPr ζM x ξ τ tol ζ hζM0 (by rw [hζM]; linarith only [hξ0])
    hξ4 hζ hζ1 n (hbig Kpr _ hKpr (by rw [hKsum]; omega) (hX3 _ (by
      have := mul_le_mul hζMtt (show tol ≤ ζ by linarith only [htolζ, hζ]) htol0.le hζM0.le
      linarith only [this])) (mul_le_one_of hζM0.le hζM1 hζ.le hζ1)) ι A f S.D hls hlive
  have hord := hOrd ζ (ξ₀ / 100) (20 * ζM) x ξ τ tol (2 + (W.p₁ - 2) / 3) sm hζ hζ4
    (by positivity) (by linarith only [hξ₀s, hsζ, hξ₀0]) (by rw [hζM]; linarith only [hξ₀ξ])
    (by rw [hζM]; linarith only [hξ0]) (by rw [hζM]; linarith only [hξ0]) hξ4
    (by rw [hζM]; linarith only [hξsm, hξ0]) (by linarith only [hξ₀s, hswν, hwνsm, hsmhi, hξ₀0])
    n (hbig KO _ hKO (by rw [hKsum]; omega) (hX1 _ (by linarith only [htolξ]))
      (by linarith only [hξ₀1]))
    ι A hrec hrt C.q.B (hBlen (by linarith only [hξ₀1])) C.dense hsmall f hco
  have hloss := hEL ζM x ξ τ tol hζM0 (by rw [hζM]; linarith only [hξ0])
    (by rw [hζM]; linarith only [hξ0]) hξ4 n
    (hbig KE ζM hKE (by rw [hKsum]; omega) (hX3 _ (by linarith only [hζMtt, htt3])) hζM1) ι A f hco
  refine hEx ζM Cpr ζ hζM0 (by rw [hζM]; linarith only [hξ4]) hC1 hζ hζ1 n
    (hbig KX _ hKX (by rw [hKsum]; omega) ?_ ?_) ι A f.a J S.D V hrec.connected hrec.sync
    hord hloss hprep
  · -- `ζ_M ζ / C ≥ (ζ_M ζ)² / K_pr ≥ tol⁶ / Q`
    have hCpos : 0 < Cpr := by linarith only [hC1]
    have hKpr0 : (0 : ℝ) < Kpr := by exact_mod_cast hKpr
    have hy0 : 0 < ζM * ζ := mul_pos hζM0 hζ
    have h1 : ζM * ζ * (ζM * ζ) / Kpr ≤ ζM * ζ / Cpr := by
      rw [div_le_div_iff₀ hKpr0 hCpos]
      have := (le_div_iff₀ hy0).mp hCle
      have e : ζM * ζ * (ζM * ζ) * Cpr = ζM * ζ * (Cpr * (ζM * ζ)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left this hy0.le
    have h3 : tol * tol * tol ≤ ζM * ζ := by
      have := mul_le_mul hζMtt (show tol ≤ ζ by linarith only [htolζ, hζ]) htol0.le hζM0.le
      linarith only [this]
    have h6 : tol * tol * tol * tol * tol * tol ≤ ζM * ζ * (ζM * ζ) := by
      have := mul_le_mul h3 h3 (by positivity) hy0.le
      have e : tol * tol * tol * tol * tol * tol = tol * tol * tol * (tol * tol * tol) := by ring
      linarith only [this, e]
    have hQK : (Kpr : ℝ) ≤ Q := by
      have : Kpr ≤ Q := by rw [hQ]; omega
      exact_mod_cast this
    rw [hX₀]
    calc tol * tol * tol * tol * tol * tol / Q ≤ tol * tol * tol * tol * tol * tol / Kpr :=
          div_le_div_of_nonneg_left (by positivity) hKpr0 hQK
      _ ≤ ζM * ζ * (ζM * ζ) / Kpr := div_le_div_of_nonneg_right h6 hKpr0.le
      _ ≤ _ := h1
  · rw [div_le_one (by linarith only [hC1])]
    have := mul_le_one_of hζM0.le hζM1 hζ.le hζ1
    linarith only [this, hC1]

end Cerny.Effective
