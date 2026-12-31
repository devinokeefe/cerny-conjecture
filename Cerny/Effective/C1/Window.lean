module

public import Cerny.Main

/-!
# Coarse and fine windows of the rank profile

A pigeonhole over coarse windows (here with `128 L` windows where `2^L ζ > 1`) and fine
flatness on a coarse window (from O'Keefe's finite `Cerny.RankGrowth.rank_iteration_one`).

A pair of lengths `s ≤ H` is a coarse window when `128 (r(s) - r(H)) ≤ r(H)`.
-/

@[expose] public section

namespace Cerny.Effective.C1

open Cerny Cerny.RankGrowth

universe u

variable {ι : Type u} {n : ℕ}

/-- `2^{clog 2 m} ≤ 2 m` for `m ≥ 1`. -/
theorem two_pow_clog_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases Nat.lt_or_ge 1 m with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
    have h2 : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) h
    rw [Nat.pred_eq_sub_one] at h1
    have : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h2]
    rw [this]; omega
  · have : m = 1 := by omega
    subst this; simp

/-- `(129/128)^{128 L} ≥ 2^L`. -/
theorem pigeon_base (L : ℕ) : (2 : ℝ) ^ L ≤ (129 / 128 : ℝ) ^ (128 * L) := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (by norm_num)
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 128 by norm_num) 128
  norm_num at this ⊢

/-- Lemma 3.2 with `128 L` windows: a nondecreasing list of lengths whose last minimal rank is at
least `ζ n`, with `2^L ζ > 1`, contains a coarse window. -/
theorem pigeon (A : DFA ι (Fin n)) {ζ : ℝ} {L : ℕ} (hL : 1 < 2 ^ L * ζ) (u : ℕ → ℕ)
    (hlast : ζ * n ≤ A.rankR (u (128 * L))) :
    ∃ j < 128 * L, 128 * (A.rankR (u j) - A.rankR (u (j + 1))) ≤ A.rankR (u (j + 1)) := by
  by_contra hne
  push Not at hne
  set M := 128 * L
  have hstep : ∀ i, i ≤ M → (129 / 128 : ℝ) ^ i * A.rankR (u M) ≤ A.rankR (u (M - i)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hne (M - (i + 1)) (by omega)
      rw [show M - (i + 1) + 1 = M - i by omega] at h2
      rw [pow_succ]
      nlinarith [A.rankR_pos (u (M - i))]
  have h := hstep M le_rfl
  rw [Nat.sub_self] at h
  have hn : A.rankR (u 0) ≤ n := by simpa using A.rankR_le_card (u 0)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (A.rankR_pos _) hn
  have hb := pigeon_base L
  have hζ : 0 < ζ := by
    by_contra h'
    push Not at h'
    have : (2 : ℝ) ^ L * ζ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h'
    linarith
  have : (2 : ℝ) ^ L * (ζ * n) ≤ (129 / 128 : ℝ) ^ M * A.rankR (u M) :=
    mul_le_mul hb hlast (by positivity) (by positivity)
  nlinarith

/-- Lemma 3.3 (fine flatness) at lengths: on a coarse window `[s, H]` the minimal rank is flat
up to `1 + n t / (12 H)` from `2 clog₂ n (s + n^2)` on. -/
theorem fine (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hn : 2 ≤ n) {s H T t : ℕ}
    (hH : 0 < H) (hco : 128 * (A.rankR s - A.rankR H) ≤ A.rankR H)
    (hT0 : 2 * Nat.clog 2 n * (s + n ^ 2) ≤ T) (hTt : T ≤ t) (htH : t ≤ H) :
    A.rankR T - A.rankR t ≤ 1 + n * t / (12 * H) := by
  set m := Nat.clog 2 n with hm
  have hm1 : 1 ≤ m := Nat.clog_pos (by norm_num) (by omega)
  set i := Nat.clog 2 m with hi
  have hi1 : n ≤ 2 ^ (2 ^ i) := by
    have h1 : m ≤ 2 ^ i := Nat.le_pow_clog (by norm_num) m
    have h2 : n ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) n
    exact h2.trans (Nat.pow_le_pow_right (by norm_num) h1)
  have hti : time (n ^ 2) s i ≤ T := by
    rw [time_formula]
    have h2 : 2 ^ i ≤ 2 * m := two_pow_clog_le hm1
    have : 2 ^ i * (s + n ^ 2) ≤ 2 * m * (s + n ^ 2) := Nat.mul_le_mul_right _ h2
    omega
  have hsmall : 64 * (A.rankR s - A.rankR H) ≤ A.rankR H / 2 := by linarith
  have hb := rank_iteration_one hc hH hi1 hsmall hti hTt htH
  have hn' : A.rankR H ≤ n := rankR_le A H
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h10 : 10 * (A.rankR s - A.rankR H) ≤ n / 12 := by linarith
  have : 10 * (A.rankR s - A.rankR H) * t / H ≤ n * t / (12 * H) := by
    rw [div_le_div_iff₀ hH0 (by positivity)]
    have := mul_le_mul_of_nonneg_right h10 ht0
    nlinarith
  linarith

/-- A real at least one is at most twice its floor. -/
theorem le_two_mul_floor {x : ℝ} (hx : 1 ≤ x) : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.one_le_floor_iff x |>.mpr hx
  linarith [Nat.lt_floor_add_one x]

/-- Lemma 3.3 in exponents: on a coarse window `[n^{e₁}, n^{e₂}]` with `e₁ ≥ 2`, the profile is
flat up to `1 + n^{1-κ}/6` on `[e₁ + γ, e₂ - κ]` when `n^γ ≥ 4 clog₂ n`. -/
theorem fine_window (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hn : 2 ≤ n)
    {e₁ e₂ γ κ : ℝ} (he₁ : 2 ≤ e₁) (hκ : 0 ≤ κ)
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
  have hκ' : e₁ ≤ e₂ - κ := by linarith
  have he2 : 2 ≤ e₂ := by linarith
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ e₂ := Real.one_le_rpow hn1 (by linarith)
  have hH : 0 < powerBudget n e₂ := Nat.floor_pos.mpr hpow1
  have hT0 : 2 * Nat.clog 2 n * (powerBudget n e₁ + n ^ 2) ≤ powerBudget n h := by
    apply Nat.le_floor
    push_cast
    have hs : (powerBudget n e₁ : ℝ) ≤ (n : ℝ) ^ e₁ := powerBudget_le e₁
    have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ e₁ := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by exact_mod_cast he₁)
    have he : (n : ℝ) ^ e₁ * (n : ℝ) ^ γ ≤ (n : ℝ) ^ h := by
      rw [← Real.rpow_add hn0]; exact Real.rpow_le_rpow_of_exponent_le hn1 hh
    have hc0 : (0 : ℝ) ≤ Nat.clog 2 n := Nat.cast_nonneg _
    have hpe : 0 ≤ (n : ℝ) ^ e₁ := by positivity
    nlinarith
  have hTt : powerBudget n h ≤ powerBudget n h' := powerBudget_mono hn1 hhh
  have htH : powerBudget n h' ≤ powerBudget n e₂ := powerBudget_mono hn1 (by linarith)
  have hf := fine A hc hn hH hco hT0 hTt htH
  refine hf.trans (add_le_add le_rfl ?_)
  -- `t / H ≤ 2 n^{-κ}`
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

end Cerny.Effective.C1
