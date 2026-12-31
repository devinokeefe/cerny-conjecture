module

public import Cerny.Effective.Vendor.B.FanLimit
public import Cerny.Effective.Interfaces

/-!
# Explicit form of `Cerny.Fan.eventually_fans`

`fans_at` (modified copy) is applied with the reciprocal `r = ⌊1/α⌋ + 1` and the fan
exponent `costXi τ r = τ/(2(costExp r + 1))`. The closure exponent of the fan cost is
`costExp r = 864 r³ + 3036 r² + 1784 r + 4 ≤ 1000 (r+1)³`, so `costXi τ r ≥ α³τ/54002`,
linear in the slack `τ`. A fan of size `⌈n^ξ⌉` contains fans of every smaller size
(`fanAt_restrict`), so `fans_general` gives the fans at every exponent `ξ' ≤ α³τ/54002`,
in particular at `(αβτ/64)^64` (`FansExplicit`).
-/

@[expose] public section

namespace Cerny.Effective.B

open Cerny Cerny.Fan Cerny.Effective.Fan Cerny.Effective.Fan.GrowthAt

universe u

theorem costExp_eq (r : ℕ) : costExp r = 864 * r ^ 3 + 3036 * r ^ 2 + 1784 * r + 4 := by
  unfold costExp factorExp reserveExp intervalsExp commandExp precisionExp widthExp cut
  ring

theorem costExp_le (r : ℕ) : costExp r ≤ 1000 * (r + 1) ^ 3 := by
  rw [costExp_eq]
  nlinarith [sq_nonneg (r : ℕ), Nat.zero_le r]

/-- A fan of size `s` contains a fan of every size `s' ≤ s`. -/
theorem fanAt_restrict {σ ι : Type*} {A : DFA ι σ} {x y : σ} {R : Finset σ} {s s' L : ℕ}
    (h : A.FanAt x y R s L) (hs : s' ≤ s) : A.FanAt x y R s' L := by
  obtain ⟨z, w, hl, hx, hy, hi⟩ := h
  refine ⟨z, fun i => w (Fin.castLE hs i), fun i => hl _, fun i => hx _, fun i => hy _, ?_⟩
  intro i j hij
  exact Fin.castLE_injective hs (hi hij)

/-- The fan exponent is at least `α³τ/54002` when `r ≤ 2/α`. -/
theorem costXi_ge {α τ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ) {r : ℕ}
    (hr2 : (r : ℝ) ≤ 2 / α) : α ^ 3 * τ / 54002 ≤ costXi τ r := by
  have hc : (costExp r : ℝ) ≤ 1000 * (r + 1) ^ 3 := by exact_mod_cast costExp_le r
  have h1α : 1 ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith
  have hr3 : ((r : ℝ) + 1) ≤ 3 / α := by
    have e : 3 / α = 2 / α + 1 / α := by ring
    linarith
  have hα3 : 0 < α ^ 3 := by positivity
  have hr3' : ((r : ℝ) + 1) ^ 3 * α ^ 3 ≤ 27 := by
    have h := pow_le_pow_left₀ (by positivity) hr3 3
    have e : (3 / α) ^ 3 * α ^ 3 = 27 := by field_simp; norm_num
    calc ((r : ℝ) + 1) ^ 3 * α ^ 3 ≤ (3 / α) ^ 3 * α ^ 3 :=
          mul_le_mul_of_nonneg_right h hα3.le
      _ = 27 := e
  have hα31 : α ^ 3 ≤ 1 := pow_le_one₀ hα.le hα1
  have hden : 2 * ((costExp r : ℝ) + 1) * α ^ 3 ≤ 54002 := by nlinarith
  unfold costXi
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- The three size conditions of `fans_at`, from `log n ≥ (4096/a)^64` and `ξ ≥ a³/54002`. -/
theorem fan_sizes {n : ℕ} {a ξ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hξlow : a ^ 3 / 54002 ≤ ξ)
    (hn0 : 0 < (n : ℝ)) (hΛ : (4096 / a) ^ 64 ≤ Real.log n) :
    2 ≤ (n : ℝ) ^ ξ ∧ Real.log n / (n : ℝ) ^ ξ < Real.log (9 / 8) ∧ 8 / a < n := by
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξlow
  set Λ := Real.log n with hΛdef
  have hexp : Real.exp Λ = n := by rw [hΛdef, Real.exp_log hn0]
  have hb1 : 1 ≤ 4096 / a := by rw [le_div_iff₀ ha0]; linarith
  have ha6 : 0 < a ^ 6 := by positivity
  have hΛ6 : 4096 ^ 6 / a ^ 6 ≤ Λ := by
    have h := pow_le_pow_right₀ hb1 (show 6 ≤ 64 by norm_num)
    rw [div_pow] at h
    linarith
  have ha61 : a ^ 6 ≤ 1 := pow_le_one₀ ha0.le ha1
  have ha31 : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le ha1
  have hΛa : 4096 ^ 6 ≤ Λ * a ^ 6 := (div_le_iff₀ ha6).mp hΛ6
  have hΛbig : 4096 ^ 6 ≤ Λ := by nlinarith
  have hΛ0 : 0 < Λ := by linarith
  -- ξ Λ a³ ≥ 4096⁶ / 54002
  have hξΛ : 4096 ^ 6 / 54002 ≤ ξ * Λ * a ^ 3 := by
    have h1 : a ^ 3 / 54002 * Λ ≤ ξ * Λ := mul_le_mul_of_nonneg_right hξlow hΛ0.le
    have e : a ^ 3 / 54002 * Λ * a ^ 3 = Λ * a ^ 6 / 54002 := by ring
    have h2 : 4096 ^ 6 / 54002 ≤ a ^ 3 / 54002 * Λ * a ^ 3 := by rw [e]; linarith
    nlinarith [pow_pos ha0 3]
  have hξΛ1 : 1 ≤ ξ * Λ := by nlinarith [pow_pos ha0 3]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hn0, ← hΛdef]
    have := Real.add_one_le_exp (Λ * ξ)
    nlinarith
  · have hl : 1 / 9 ≤ Real.log (9 / 8) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
      norm_num at this ⊢; linarith
    rw [Real.rpow_def_of_pos hn0, ← hΛdef, div_lt_iff₀ (Real.exp_pos _)]
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Λ * ξ by positivity)
    -- ξ² Λ > 18: (ξ Λ a³)² ≥ (4096⁶/54002)² and Λ a⁶ ≤ ... use ξ²Λ·(Λ a⁶) = (ξΛa³)²
    have hsq : (4096 ^ 6 / 54002) ^ 2 ≤ (ξ * Λ * a ^ 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hξΛ 2
    have e : (ξ * Λ * a ^ 3) ^ 2 = (ξ ^ 2 * Λ) * (Λ * a ^ 6) := by ring
    have hΛa6 : Λ * a ^ 6 ≤ Λ := by nlinarith
    have hξ2 : 18 < ξ ^ 2 * Λ := by
      by_contra hcon
      rw [not_lt] at hcon
      have h1 : (ξ ^ 2 * Λ) * (Λ * a ^ 6) ≤ 18 * Λ :=
        mul_le_mul hcon hΛa6 (by positivity) (by norm_num)
      have h2 : (4096 ^ 6 / 54002) ^ 2 ≤ 18 * Λ := by rw [e] at hsq; linarith
      -- but Λ * a⁶ ≥ 4096⁶ forces ξ²Λ·Λa⁶ ≥ ... ; compare with Λ a⁶ ≤ 1 · Λ
      have h3 : (ξ ^ 2 * Λ) * 4096 ^ 6 ≤ (ξ ^ 2 * Λ) * (Λ * a ^ 6) :=
        mul_le_mul_of_nonneg_left hΛa (by positivity)
      have h4 : (4096 ^ 6 / 54002) ^ 2 ≤ (ξ ^ 2 * Λ) * (Λ * a ^ 6) := by rw [e] at hsq; exact hsq
      nlinarith
    have : 9 * Λ < (Λ * ξ) ^ 2 / 2 := by nlinarith
    nlinarith
  · have h2 : 8 / a ≤ Λ := by
      have ha : a ^ 6 ≤ a := by
        calc a ^ 6 ≤ a ^ 1 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
          _ = a := pow_one a
      rw [div_le_iff₀ ha0]
      nlinarith
    have h3 : Λ < n := by have := Real.add_one_le_exp Λ; rw [hexp] at this; linarith
    linarith

/-- The reciprocal `r = ⌊1/α⌋ + 1` of `Cerny.Fan.exists_reciprocal`, with `r ≤ 2/α`. -/
theorem reciprocal {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ 2 / α ∧ ∀ n h : ℕ, α * n ≤ (h : ℝ) → n ≤ h * r := by
  obtain ⟨r, hrdef⟩ : ∃ r : ℕ, r = ⌊1 / α⌋₊ + 1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by omega
  have hrα : 1 / α < r := by rw [hrdef]; push_cast; exact Nat.lt_floor_add_one _
  have hr2 : (r : ℝ) ≤ 2 / α := by
    rw [hrdef]; push_cast
    have := Nat.floor_le (show 0 ≤ 1 / α by positivity)
    have : 1 ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith
    have e : 2 / α = 1 / α + 1 / α := by ring
    linarith
  refine ⟨r, hr0, hr2, ?_⟩
  intro n h hdh
  have h₀ : (0 : ℝ) < r := lt_trans (by positivity) hrα
  have ht := (div_lt_iff₀ hα).mp hrα
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  nlinarith [mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hdh h₀.le]

/-- His fans at every exponent `ξ' ≤ α³τ/54002`, which is linear in the slack `τ`: the fan
exponent is `costXi τ r = τ/(2(costExp r + 1))` with `r` depending on `α` only. -/
theorem fans_general (τ β α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (n : ℕ) (hn : big 64 (α * β * τ / 64) ≤ n)
    {ξ' : ℝ} (hξ' : ξ' ≤ α ^ 3 * τ / 54002)
    (ι : Type u) (A : DFA ι (Fin n)) (R : Finset (Fin n))
    (hconn : A.StronglyConnected) (hsync : A.Synchronizing) (hc : A.LargeCongruences β)
    (hR : α * (n : ℝ) ≤ R.card) (hp : A.Protected R ⌊(n : ℝ) ^ (1 + τ)⌋₊) :
    (n : ℝ) ≤ R.card * ((64 : ℕ) / α) ∧ ∀ x y : Fin n, x ≠ y →
      A.FanAt x y R (Fan.size n ξ') ⌊(n : ℝ) ^ (1 + τ)⌋₊ := by
  -- the reciprocal
  obtain ⟨r, hr0, hr2, hd⟩ := reciprocal hα hα1
  -- the exponents
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = α * β * τ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [hadef]; positivity
  have hαβ : α * β ≤ 1 := by nlinarith
  have ha1 : a ≤ 1 := by rw [hadef]; nlinarith
  have hατ : a ≤ α * τ := by rw [hadef]; nlinarith [mul_pos hα hτ]
  have haα : a ^ 3 ≤ α ^ 3 * τ := by
    have h2 : a ^ 3 ≤ (α * τ) ^ 3 := pow_le_pow_left₀ ha0.le hατ 3
    have h3 : τ ^ 3 ≤ τ := by
      calc τ ^ 3 ≤ τ ^ 1 := pow_le_pow_of_le_one hτ.le hτ1 (by norm_num)
        _ = τ := pow_one τ
    calc a ^ 3 ≤ (α * τ) ^ 3 := h2
      _ = α ^ 3 * τ ^ 3 := by ring
      _ ≤ α ^ 3 * τ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hξlow : a ^ 3 / 54002 ≤ costXi τ r :=
    le_trans (div_le_div_of_nonneg_right haα (by norm_num)) (costXi_ge hα hα1 hτ hr2)
  have hξ'ξ : ξ' ≤ costXi τ r := hξ'.trans (costXi_ge hα hα1 hτ hr2)
  -- the size threshold
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hnpos : 0 < n := by exact_mod_cast hn0
  have hΛ : (4096 / a) ^ 64 ≤ Real.log n := by
    have h := (Real.le_log_iff_exp_le hn0).mpr hn
    have e : ((64 : ℕ) : ℝ) / (α * β * τ / 64) = 4096 / a := by
      rw [hadef]; push_cast; field_simp; norm_num
    rwa [e] at h
  obtain ⟨hb, hg, h8⟩ := fan_sizes ha0 ha1 hξlow hn0 hΛ
  have hk : (cut r : ℝ) / β < n := by
    unfold cut
    push_cast
    have h1 : 4 * (r : ℝ) / β ≤ 8 / a := by
      rw [div_le_div_iff₀ hβ ha0, hadef]
      have : (r : ℝ) * α ≤ 2 := by rw [le_div_iff₀ hα] at hr2; linarith
      have : (r : ℝ) * α * (β * τ) ≤ 2 * β := by nlinarith [mul_pos hβ hτ]
      nlinarith
    linarith
  -- apply the modified copy
  obtain ⟨hdense, hfan⟩ := fans_at (α := α) hβ hr0 hd (cost_at r hτ hb hnpos)
    (growth_at hnpos hg) hk ι A R hconn hsync hc hR hp
  refine ⟨?_, fun x y hxy => fanAt_restrict (hfan x y hxy) ?_⟩
  · have h1 : (n : ℝ) ≤ R.card * r := by exact_mod_cast hdense
    have h2 : (r : ℝ) ≤ ((64 : ℕ) : ℝ) / α := by
      refine hr2.trans ?_
      push_cast
      exact div_le_div_of_nonneg_right (by norm_num) hα.le
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  · unfold size
    apply Nat.ceil_mono
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos) hξ'ξ

/-- `FansExplicit` with the constant `64`. -/
theorem fans_explicit_64 : FansExplicit.{u} 64 := by
  intro τ β α hα hα1 hβ hβ1 hτ hτ1 n hn ι A R hconn hsync hc hR hp
  have hS : (α * β * τ / ((64 : ℕ) : ℝ)) ^ 64 ≤ α ^ 3 * τ / 54002 := by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = α * β * τ / ((64 : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hu]
    have hx1 : α * β * τ ≤ 1 := by
      have : α * β ≤ 1 := by nlinarith
      nlinarith [mul_pos hα hβ]
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hu1 : u ≤ 1 := by rw [hu, div_le_one (by norm_num)]; push_cast; linarith
    have h1 : u ^ 64 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
    have h2 : u ^ 3 = α ^ 3 * (β ^ 3 * τ ^ 3) / 262144 := by rw [hu]; push_cast; ring
    have h3 : β ^ 3 * τ ^ 3 ≤ τ := by
      have hb3 : β ^ 3 ≤ 1 := pow_le_one₀ hβ.le hβ1
      have he3 : τ ^ 3 ≤ τ := by
        calc τ ^ 3 ≤ τ ^ 1 := pow_le_pow_of_le_one hτ.le hτ1 (by norm_num)
          _ = τ := pow_one τ
      calc β ^ 3 * τ ^ 3 ≤ 1 * τ := mul_le_mul hb3 he3 (by positivity) (by norm_num)
        _ = τ := one_mul τ
    have h4 : α ^ 3 * (β ^ 3 * τ ^ 3) ≤ α ^ 3 * τ := mul_le_mul_of_nonneg_left h3 (by positivity)
    calc u ^ 64 ≤ u ^ 3 := h1
      _ = α ^ 3 * (β ^ 3 * τ ^ 3) / 262144 := h2
      _ ≤ α ^ 3 * τ / 262144 := div_le_div_of_nonneg_right h4 (by norm_num)
      _ ≤ α ^ 3 * τ / 54002 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  have hn' : big 64 (α * β * τ / 64) ≤ n := by
    have e : ((64 : ℕ) : ℝ) = 64 := by norm_num
    rw [← e]; exact hn
  exact fans_general τ β α hα hα1 hβ hβ1 hτ hτ1 n hn' hS ι A R hconn hsync hc hR hp

theorem fans_explicit_proof : ∃ K : ℕ, 0 < K ∧ FansExplicit.{u} K :=
  ⟨64, by norm_num, fans_explicit_64⟩

end Cerny.Effective.B
