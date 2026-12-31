module

public import Cerny.Main
public import Cerny.Effective.C1.Windows

/-!
# The window below the quadratic scale

At one size: with a mixer of length `n^t`, `t < 2`, the comparison length
`n^t + n` (`Cerny.HasMixer.wordComparison`) replaces `n^2` in fine flatness. A pigeonhole of
ratio `r = 2^{-19}` gives a coarse window `[n^{2-w}, n^{2-rw}]`; with `ξ = w/80` the profile is
fine on `[2 - 40ξ, 2 - 40 c₃ ξ]`, `c₃ = 2^{-17}`.
-/

@[expose] public section

namespace Cerny.Effective.C1

open Cerny Cerny.RankGrowth

universe u

variable {ι : Type u} {n : ℕ}

/-- Lemma 3.3 (fine flatness) with a general comparison length `L₀`. -/
theorem fine_gen (A : DFA ι (Fin n)) {L₀ : ℕ} (hcomp : A.WordComparison L₀ (1 / 2))
    (hn : 2 ≤ n) {s H T t : ℕ} (hH : 0 < H) (hco : 128 * (A.rankR s - A.rankR H) ≤ A.rankR H)
    (hT0 : 2 * Nat.clog 2 n * (s + L₀) ≤ T) (hTt : T ≤ t) (htH : t ≤ H) :
    A.rankR T - A.rankR t ≤ 1 + n * t / (12 * H) := by
  set m := Nat.clog 2 n with hm
  have hm1 : 1 ≤ m := Nat.clog_pos (by norm_num) (by omega)
  set i := Nat.clog 2 m with hi
  have hi1 : n ≤ 2 ^ (2 ^ i) := by
    have h1 : m ≤ 2 ^ i := Nat.le_pow_clog (by norm_num) m
    have h2 : n ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) n
    exact h2.trans (Nat.pow_le_pow_right (by norm_num) h1)
  have hti : time L₀ s i ≤ T := by
    rw [time_formula]
    have h2 : 2 ^ i ≤ 2 * m := two_pow_clog_le hm1
    have : 2 ^ i * (s + L₀) ≤ 2 * m * (s + L₀) := Nat.mul_le_mul_right _ h2
    omega
  set U := A.rankR H / 2 with hU
  set D := A.rankR s - A.rankR H with hD
  have hu : 0 < U := half_pos (A.rankR_pos H)
  have hsmall : 64 * D ≤ U := by rw [hU, hD]; linarith
  have hb := hcomp.rank_iteration (U := U) (D := D) hH rfl rfl hsmall i t (hti.trans hTt) htH
  have hn' : A.rankR H ≤ n := rankR_le A H
  have hratio : 8 * D / U ≤ 1 / 2 := by
    rw [div_le_iff₀ hu]; linarith
  have hD0 : 0 ≤ 8 * D / U ∨ 8 * D / U < 0 := le_or_gt 0 _
  have hfirst : U / 8 * (8 * D / U) ^ (2 ^ i) ≤ 1 := by
    rcases hD0 with h0 | h0
    · have hpow := pow_le_pow_left₀ h0 hratio (2 ^ i)
      have hi' : (n : ℝ) ≤ (2 : ℝ) ^ (2 ^ i) := by exact_mod_cast hi1
      have h2 : ((1 : ℝ) / 2) ^ (2 ^ i) = 1 / (2 : ℝ) ^ (2 ^ i) := by rw [div_pow, one_pow]
      have h3 : U / 8 * (1 / (2 : ℝ) ^ (2 ^ i)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        rw [hU]
        linarith [A.rankR_pos H]
      calc U / 8 * (8 * D / U) ^ (2 ^ i) ≤ U / 8 * ((1 : ℝ) / 2) ^ (2 ^ i) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ 1 := by rw [h2]; exact h3
    · -- `D < 0` is impossible since `s ≤ H`
      exfalso
      have hsH : s ≤ H := by
        have := le_time L₀ s i
        omega
      have : 0 ≤ D := sub_nonneg.mpr (A.rankR_antitone hsH)
      have : 0 ≤ 8 * D / U := by positivity
      linarith
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h10 : 10 * D ≤ n / 12 := by rw [hD]; linarith
  have hsecond : 10 * D * t / H ≤ n * t / (12 * H) := by
    rw [div_le_div_iff₀ hH0 (by positivity)]
    have := mul_le_mul_of_nonneg_right h10 ht0
    nlinarith
  have hmono := A.rankR_antitone hti
  linarith

/-- Lemma 3.3 in exponents with a general comparison length `L₀ ≤ n^{e₁}`. -/
theorem fine_window_gen (A : DFA ι (Fin n)) {L₀ : ℕ} (hcomp : A.WordComparison L₀ (1 / 2))
    (hn : 2 ≤ n) {e₁ e₂ γ κ : ℝ} (he₁ : 0 ≤ e₁) (hL : (L₀ : ℝ) ≤ (n : ℝ) ^ e₁) (hκ : 0 ≤ κ)
    (hco : 128 * (A.rankR (powerBudget n e₁) - A.rankR (powerBudget n e₂)) ≤
      A.rankR (powerBudget n e₂))
    (hγ : 4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ γ) {h h' : ℝ} (hh : e₁ + γ ≤ h)
    (hhh : h ≤ h') (hh' : h' ≤ e₂ - κ) :
    A.rankR (powerBudget n h) - A.rankR (powerBudget n h') ≤ 1 + (n : ℝ) ^ (1 - κ) / 6 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hγ0 : 0 ≤ γ := by
    by_contra h0
    push Not at h0
    have h1 : (n : ℝ) ^ γ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by
      exact_mod_cast (show 1 < n by omega)) h0
    have h2 : (1 : ℝ) ≤ Nat.clog 2 n := by exact_mod_cast Nat.clog_pos (by norm_num) (by omega)
    linarith
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ e₂ := Real.one_le_rpow hn1 (by linarith)
  have hH : 0 < powerBudget n e₂ := Nat.floor_pos.mpr hpow1
  have hT0 : 2 * Nat.clog 2 n * (powerBudget n e₁ + L₀) ≤ powerBudget n h := by
    apply Nat.le_floor
    push_cast
    have hs : (powerBudget n e₁ : ℝ) ≤ (n : ℝ) ^ e₁ := powerBudget_le e₁
    have he : (n : ℝ) ^ e₁ * (n : ℝ) ^ γ ≤ (n : ℝ) ^ h := by
      rw [← Real.rpow_add hn0]; exact Real.rpow_le_rpow_of_exponent_le hn1 hh
    have hc0 : (0 : ℝ) ≤ Nat.clog 2 n := Nat.cast_nonneg _
    have hpe : 0 ≤ (n : ℝ) ^ e₁ := by positivity
    nlinarith
  have hTt : powerBudget n h ≤ powerBudget n h' := powerBudget_mono hn1 hhh
  have htH : powerBudget n h' ≤ powerBudget n e₂ := powerBudget_mono hn1 (by linarith)
  have hf := fine_gen A hcomp hn hH hco hT0 hTt htH
  refine hf.trans (add_le_add le_rfl ?_)
  have ht : (powerBudget n h' : ℝ) ≤ (n : ℝ) ^ (e₂ - κ) :=
    (powerBudget_le h').trans (Real.rpow_le_rpow_of_exponent_le hn1 hh')
  have hH2 : (n : ℝ) ^ e₂ ≤ 2 * powerBudget n e₂ := le_two_mul_floor hpow1
  have hHp : (0 : ℝ) < powerBudget n e₂ := by exact_mod_cast hH
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have e1 : (n : ℝ) ^ (1 - κ) * (12 * powerBudget n e₂) =
      6 * (n * (n : ℝ) ^ (-κ)) * (2 * powerBudget n e₂) := by
    rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]; ring
  have e2 : (n : ℝ) ^ (e₂ - κ) = (n : ℝ) ^ e₂ * (n : ℝ) ^ (-κ) := by
    rw [sub_eq_add_neg, Real.rpow_add hn0]
  rw [e1]
  have hk0 : 0 ≤ (n : ℝ) ^ (-κ) := by positivity
  calc (n : ℝ) * powerBudget n h' * 6 ≤ n * ((n : ℝ) ^ e₂ * (n : ℝ) ^ (-κ)) * 6 := by
        rw [← e2]; gcongr
    _ ≤ 6 * (n * (n : ℝ) ^ (-κ)) * (2 * powerBudget n e₂) := by
        have := mul_le_mul_of_nonneg_left hH2 (by positivity : (0 : ℝ) ≤ 6 * n * (n : ℝ) ^ (-κ))
        nlinarith

/-- The comparison length of a mixer of length `n^t` with diameter `n^{-12}`. -/
theorem mixer_comparison (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hn : 1 ≤ n) {t : ℝ}
    (hm : HasMixer A (powerBudget n t) ((n : ℝ) ^ (-12 : ℝ))) :
    A.WordComparison (powerBudget n t + n) (1 / 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hε : (n : ℝ) ^ (-12 : ℝ) ≤ 1 / (Fintype.card (Fin n) : ℝ) ^ 2 := by
    rw [Fintype.card_fin, Real.rpow_neg (by linarith), one_div]
    apply inv_anti₀ (by positivity)
    have : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    simpa using this
  simpa [Fintype.card_fin] using hm.wordComparison hc hε

/-- The pre-two window (Lemma 3.8): a coarse window `[n^{2-w}, n^{2-rw}]` with `r = 2^{-19}`,
fine on `[2 - w/2, 2 - 2 r w]` up to `1 + n^{1 - r w}/6`. -/
theorem pretwo_window (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hn : 2 ≤ n) {ζ t w₃ : ℝ} {L : ℕ} (hζ : 0 < ζ) (hL : 1 < 2 ^ L * ζ)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold) (ht1 : 1 < t) (hw : 0 < w₃)
    (hw2 : w₃ ≤ (2 - t) / 2)
    (hm : HasMixer A (powerBudget n t) ((n : ℝ) ^ (-12 : ℝ)))
    (hlog : 4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * w₃))
    (hroom : 2 ≤ (n : ℝ) ^ ((2 - t) / 2)) (hfl : 2 / ζ ≤ (n : ℝ)) :
    ∃ w : ℝ, (1 / 2 ^ 19 : ℝ) ^ (128 * L) * w₃ ≤ w ∧ w ≤ w₃ ∧
      128 * (A.rankR (powerBudget n (2 - w)) - A.rankR (powerBudget n (2 - w / 2 ^ 19))) ≤
        A.rankR (powerBudget n (2 - w / 2 ^ 19)) ∧
      ∀ h h' : ℝ, 2 - w / 2 ≤ h → h ≤ h' → h' ≤ 2 - 2 * (w / 2 ^ 19) →
        A.rankR (powerBudget n h) - A.rankR (powerBudget n h') ≤
          1 + (n : ℝ) ^ (1 - w / 2 ^ 19) / 6 := by
  set M := 128 * L with hM
  set r : ℝ := 1 / 2 ^ 19 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr]; norm_num
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  set u : ℕ → ℕ := fun j => powerBudget n (2 - r ^ j * w₃) with hu
  have hlast : ζ * n ≤ A.rankR (u M) := by
    apply rank_floor_pow A hs ht
    have hrw : 0 ≤ r ^ M * w₃ := by positivity
    have h1 : (n : ℝ) ^ (2 - r ^ M * w₃) ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h2 : 2 ≤ ζ * n := by rwa [div_le_iff₀' hζ] at hfl
    have h3 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by norm_num
    rw [h3] at h1
    have : 2 * (n : ℝ) ^ 2 ≤ ζ * (n : ℝ) ^ 3 := by nlinarith
    linarith
  obtain ⟨j, hj, hco⟩ := pigeon A hL u hlast
  set w := r ^ j * w₃ with hwdef
  have hnext : r ^ (j + 1) * w₃ = w / 2 ^ 19 := by rw [hwdef, pow_succ, hr]; ring
  have hwβ : r ^ M * w₃ ≤ w := by
    have h1 : r ^ M ≤ r ^ j := pow_le_pow_of_le_one hr0.le hr1 (by omega)
    exact mul_le_mul_of_nonneg_right h1 hw.le
  have hww : w ≤ w₃ := by
    have : r ^ j ≤ 1 := pow_le_one₀ hr0.le hr1
    rw [hwdef]; nlinarith
  have hw0 : 0 < w := by positivity
  have hco' : 128 * (A.rankR (powerBudget n (2 - w)) - A.rankR (powerBudget n (2 - w / 2 ^ 19))) ≤
      A.rankR (powerBudget n (2 - w / 2 ^ 19)) := by
    have := hco
    simp only [hu] at this
    rw [hnext] at this
    exact this
  refine ⟨w, hwβ, hww, hco', fun h h' hh hhh hh' => ?_⟩
  -- the comparison length `n^t + n ≤ n^{2-w}`
  have hcomp := mixer_comparison A hc (by omega) hm
  have hL0 : ((powerBudget n t + n : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 - w) := by
    push_cast
    have h1 : (powerBudget n t : ℝ) ≤ (n : ℝ) ^ t := powerBudget_le t
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ t := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 ht1.le
    have h3 : (n : ℝ) ^ t * (n : ℝ) ^ ((2 - t) / 2) ≤ (n : ℝ) ^ (2 - w) := by
      rw [← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have : 0 ≤ (n : ℝ) ^ t := by positivity
    nlinarith
  have hwβ2 : r ^ M * w₃ ≤ w / 2 := by
    have h1 : r ^ M = r ^ (M - 1) * r := by rw [← pow_succ]; congr 1; omega
    have h2 : r ^ (M - 1) ≤ r ^ j := pow_le_pow_of_le_one hr0.le hr1 (by omega)
    have h3 : r ^ M * w₃ ≤ r * w := by
      rw [h1, hwdef]
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ r * w₃)
      nlinarith
    have h4 : r * w ≤ w / 2 := by rw [hr]; nlinarith
    exact h3.trans h4
  have hγ : 4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ (w / 2) :=
    hlog.trans (Real.rpow_le_rpow_of_exponent_le hn1 hwβ2)
  exact fine_window_gen A hcomp hn (e₁ := 2 - w) (e₂ := 2 - w / 2 ^ 19) (γ := w / 2)
    (κ := w / 2 ^ 19) (by linarith) hL0 (by positivity) hco' hγ (by linarith) hhh (by linarith)

end Cerny.Effective.C1
