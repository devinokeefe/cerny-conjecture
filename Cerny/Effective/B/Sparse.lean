module

public import Cerny.Effective.B.Fans
public import Cerny.Effective.Vendor.B.PhaseFastPair

/-!
# Explicit form of `Cerny.FastPair.eventually_sparse`

`sparse_at` (modified copy) is applied with `r = ⌊1/α⌋ + 1`, the fan slack
`τ = min (η/4) (1/20) ≥ η/20` and the fan exponent `costXi τ r ≥ α³τ/54002`, where
`costExp r` depends on `α` only. So the sparse exponent `localXi η r = costXi τ r / 4` is
at least `α³η/4320160`, linear in `η` (`sparse_general`). A smaller exponent makes the
price hypothesis stronger and the sparse law weaker (`SparseLaw.mono`), so the result holds
at `(αβη/2048)^2048` (`SparseExplicit`) and at `η (αβ/2048)^2048` (`SparseExplicitLinear`).
-/

@[expose] public section

namespace Cerny.Effective.B

open Cerny Cerny.Effective.Fan Cerny.Effective.FastPair

universe u

/-- A sparse law for more sets with a smaller error is a sparse law for fewer sets with a
larger error. -/
theorem SparseLaw.mono {α σ Ω : Type*} [Fintype Ω] {A : DFA α σ} {d : FiniteLaw Ω}
    {W : Ω → List α} {D D' : ℕ} {ε ε' : ℝ} (h : SparseLaw A d W D ε) (hD : D' ≤ D)
    (hε : ε ≤ ε') : SparseLaw A d W D' ε' :=
  fun x y S hS => (h x y S fun a => (hS a).trans hD).trans hε

/-- `L ≤ n^y` from `L ≤ y log n`. -/
theorem le_rpow_of_le_mul_log {n : ℕ} {y L : ℝ} (hn0 : 0 < (n : ℝ)) (h : L ≤ y * Real.log n) :
    L ≤ (n : ℝ) ^ y := by
  rw [Real.rpow_def_of_pos hn0]
  have := Real.add_one_le_exp (Real.log n * y)
  nlinarith

/-- `C log n < n^y` from `2C < y² log n`. -/
theorem mul_log_lt_rpow {n : ℕ} {y C : ℝ} (hn0 : 0 < (n : ℝ)) (hy : 0 < y)
    (hΛ : 0 < Real.log n) (h : 2 * C < y ^ 2 * Real.log n) :
    C * Real.log n < (n : ℝ) ^ y := by
  rw [Real.rpow_def_of_pos hn0]
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Real.log n * y by positivity)
  have : C * Real.log n < (Real.log n * y) ^ 2 / 2 := by
    have e : (Real.log n * y) ^ 2 / 2 = Real.log n * (y ^ 2 * Real.log n) / 2 := by ring
    rw [e]
    nlinarith
  nlinarith [mul_pos hΛ hy]

/-- The conclusion of `RankGrowth.eventually_iteration_index` from `2 log₂ n ≤ n^δ`. -/
theorem iteration_index_at {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : 0 ≤ δ)
    (h : 2 * Real.log n / Real.log 2 ≤ (n : ℝ) ^ δ) :
    ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ δ ∧ n ≤ 2 ^ (2 ^ i) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  refine ⟨i, hi, ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log n < (2 : ℝ) ^ i * Real.log 2 := by
    rw [pow_succ] at hi'
    have := h.trans_lt hi'
    rw [div_lt_iff₀ hl2] at this
    linarith
  have h2 : (n : ℝ) < (2 : ℝ) ^ (2 ^ i) := by
    have hp : (0 : ℝ) < n := by linarith
    rw [← Real.log_lt_log_iff hp (by positivity), Real.log_pow]
    push_cast
    linarith
  exact_mod_cast h2.le

/-- The size conditions of `sparse_at`, from `log n ≥ (4096/a)^64` with `a = αβτ`. -/
theorem sparse_conditions {n r : ℕ} {α β τ a ξ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hτ0 : 0 < τ)
    (hτ1 : τ ≤ 1 / 20) (hadef : a = α * β * τ) (ha0 : 0 < a) (ha1 : a ≤ 1) (haτ : a ≤ τ)
    (hξlow : a ^ 3 / 54002 ≤ ξ) (hr2 : (r : ℝ) ≤ 2 / α) (hn0 : 0 < (n : ℝ))
    (hΛa : (4096 / a) ^ 64 ≤ Real.log n) :
    13 * Nat.clog 2 n * n ^ 2 ≤ powerBudget n (2 + τ) ∧ 3 ≤ (n : ℝ) ^ τ ∧
      Real.exp 1 * (↑(6 * r ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (ξ / 2) ∧
      (Fan.cut r : ℝ) / β < n ∧ 2 ≤ (n : ℝ) ^ ξ ∧
      Real.log n / (n : ℝ) ^ ξ < Real.log (9 / 8) ∧ 2 ≤ n := by
  obtain ⟨hb2, hg9, h8⟩ := fan_sizes ha0 ha1 hξlow hn0 hΛa
  have hnpos : 0 < n := by exact_mod_cast hn0
  set Λ := Real.log n with hΛdef
  have hb4 : 1 ≤ 4096 / a := by rw [le_div_iff₀ ha0]; linarith
  have hΛ6 : 4096 ^ 6 / a ^ 6 ≤ Λ := by
    have h := pow_le_pow_right₀ hb4 (show 6 ≤ 64 by norm_num)
    rw [div_pow] at h
    linarith
  have ha6 : a ^ 6 ≤ 1 := pow_le_one₀ ha0.le ha1
  have ha31 : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le ha1
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ6
  -- every exponent used below is at least a³/108004
  have hy : ∀ y : ℝ, a ^ 3 / 108004 ≤ y → 4096 ^ 6 / 108004 / a ^ 3 ≤ y * Λ := by
    intro y hy0
    have h1 : a ^ 3 / 108004 * (4096 ^ 6 / a ^ 6) ≤ y * Λ :=
      mul_le_mul hy0 hΛ6 (by positivity) (le_trans (by positivity) hy0)
    have e : a ^ 3 / 108004 * (4096 ^ 6 / a ^ 6) = 4096 ^ 6 / 108004 / a ^ 3 := by
      field_simp
    linarith
  have hbigL : ∀ L : ℝ, L ≤ 72 / a ^ 2 → L ≤ 4096 ^ 6 / 108004 / a ^ 3 := by
    intro L hL
    refine hL.trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have ha2 : 0 < a ^ 2 := by positivity
    nlinarith
  have hpow : ∀ (y L : ℝ), a ^ 3 / 108004 ≤ y → L ≤ 72 / a ^ 2 → L ≤ (n : ℝ) ^ y :=
    fun y L hy0 hL => le_rpow_of_le_mul_log hn0 ((hbigL L hL).trans (hy y hy0))
  have h72 : (13 : ℝ) ≤ 72 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [pow_le_one₀ ha0.le ha1 (n := 2)]
  have hτy : a ^ 3 / 108004 ≤ τ / 2 := by
    have : a ^ 3 ≤ a := by
      calc a ^ 3 ≤ a ^ 1 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
        _ = a := pow_one a
    linarith
  have hξy : a ^ 3 / 108004 ≤ ξ / 2 := by linarith
  have hr' : (r : ℝ) * α ≤ 2 := by rw [le_div_iff₀ hα] at hr2; linarith
  have har : (r : ℝ) * a ≤ 2 := by
    have : a ≤ α := by
      rw [hadef]
      have : β * τ ≤ 1 := by nlinarith
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  refine ⟨?_, hpow _ _ (by linarith) (by linarith), ?_, ?_, hb2, hg9, ?_⟩
  · refine Cerny.Effective.Scale.route_short_at (hpow _ _ hτy h72) ?_ hnpos
    refine iteration_index_at hnpos (by linarith) ?_
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at this ⊢; linarith
    have h1 : 2 * Λ / Real.log 2 ≤ 4 * Λ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    refine h1.trans (mul_log_lt_rpow hn0 (by linarith) hΛ0 ?_).le
    have h2 : (a / 2) ^ 2 ≤ (τ / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : (a / 2) ^ 2 * (4096 ^ 6 / a ^ 6) ≤ (τ / 2) ^ 2 * Λ :=
      mul_le_mul h2 hΛ6 (by positivity) (by positivity)
    have e : (a / 2) ^ 2 * (4096 ^ 6 / a ^ 6) = 4096 ^ 6 / 4 / a ^ 4 := by
      field_simp; norm_num
    have h4 : 8 < 4096 ^ 6 / 4 / a ^ 4 := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [pow_le_one₀ ha0.le ha1 (n := 4)]
    linarith
  · have hra : ((r : ℝ) * a) ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg r) ha0.le) har 2
      norm_num at h ⊢; linarith
    have hL : 1 + 6 * (r : ℝ) ^ 2 ≤ 72 / a ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have e : (1 + 6 * (r : ℝ) ^ 2) * a ^ 2 = a ^ 2 + 6 * ((r : ℝ) * a) ^ 2 := by ring
      rw [e]
      nlinarith [pow_le_one₀ ha0.le ha1 (n := 2)]
    have h1 := (hbigL _ hL).trans (hy _ hξy)
    push_cast
    calc Real.exp 1 * (6 * (r : ℝ) ^ 2) ≤ Real.exp 1 * Real.exp (6 * (r : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (6 * (r : ℝ) ^ 2)])
            (Real.exp_pos 1).le
      _ = Real.exp (1 + 6 * (r : ℝ) ^ 2) := (Real.exp_add _ _).symm
      _ ≤ (n : ℝ) ^ (ξ / 2) := by
          rw [Real.rpow_def_of_pos hn0, ← hΛdef]
          exact Real.exp_le_exp.mpr (by linarith)
  · unfold Fan.cut
    push_cast
    have h1 : 4 * (r : ℝ) / β ≤ 8 / a := by
      rw [div_le_div_iff₀ hβ ha0, hadef]
      have hβτ : β * τ ≤ β * (1 / 20) := mul_le_mul_of_nonneg_left hτ1 hβ.le
      have : (r : ℝ) * α * (β * τ) ≤ 2 * (β * (1 / 20)) :=
        mul_le_mul hr' hβτ (by positivity) (by norm_num)
      nlinarith
    linarith
  · have h88 : (8 : ℝ) ≤ 8 / a := by rw [le_div_iff₀ ha0]; linarith
    have : (2 : ℝ) < n := lt_of_le_of_lt (by linarith) h8
    exact_mod_cast this.le

/-- His sparse law at any exponent `ξS ≤ α³η/4320160`, which is linear in the slack `η`:
the fan exponent is `τ/(2(costExp r + 1))` with `τ = min (η/4) (1/20)` and `r` depending
on `α` only, and the sparse exponent is a quarter of it. -/
theorem sparse_general (η α β : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (n : ℕ) (hn : big 2048 (α * β * η / 2048) ≤ n)
    {ξS : ℝ} (hξS : ξS ≤ α ^ 3 * η / 4320160)
    (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (R : Finset (Fin n))
    (hc : A.StronglyConnected) (hs : A.Synchronizing) (hb : A.LargeCongruences β)
    (hR : α * (n : ℝ) ≤ R.card)
    (hp : ∀ v : List ι, (R.card : ℝ) - (A.act R v).card ≤ (n : ℝ) ^ (-2 + ξS) * v.length) :
    ∃ F : Stat.Draw ι, (∀ j : F.Ω, (F.word j).length ≤ powerBudget n (2 + η)) ∧
      SparseLaw A F.law F.word (powerBudget n ξS) ((n : ℝ) ^ (-ξS)) := by
  obtain ⟨r, hr0, hr2, hd⟩ := reciprocal hα hα1
  -- the slack τ and the scales x = αβη, a = αβτ
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = localTau η := ⟨_, rfl⟩
  have hτ1 : τ ≤ 1 / 20 := by rw [hτdef]; exact min_le_right _ _
  have hτη : η / 20 ≤ τ := by
    rw [hτdef]; exact le_min (by linarith) (by linarith)
  have hτ0 : 0 < τ := by linarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = α * β * η := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hxdef]; positivity
  have hαβ : α * β ≤ 1 := by nlinarith
  have hx1 : x ≤ 1 := by rw [hxdef]; nlinarith
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = α * β * τ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [hadef]; positivity
  have ha1 : a ≤ 1 := by rw [hadef]; nlinarith [mul_pos hα hβ]
  have hax : x / 20 ≤ a := by
    rw [hadef, hxdef]
    have := mul_le_mul_of_nonneg_left hτη (mul_pos hα hβ).le
    linarith
  have haτ : a ≤ τ := by rw [hadef]; nlinarith [mul_pos hβ hτ0, mul_pos hα hτ0]
  have ha3 : a ^ 3 ≤ α ^ 3 * τ := by
    have h1 : a ≤ α * τ := by rw [hadef]; nlinarith [mul_pos hα hτ0]
    have h2 : a ^ 3 ≤ (α * τ) ^ 3 := pow_le_pow_left₀ ha0.le h1 3
    have h3 : τ ^ 3 ≤ τ := by
      calc τ ^ 3 ≤ τ ^ 1 := pow_le_pow_of_le_one hτ0.le (by linarith) (by norm_num)
        _ = τ := pow_one τ
    calc a ^ 3 ≤ (α * τ) ^ 3 := h2
      _ = α ^ 3 * τ ^ 3 := by ring
      _ ≤ α ^ 3 * τ := mul_le_mul_of_nonneg_left h3 (by positivity)
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℝ, ξ = costXi τ r := ⟨_, rfl⟩
  have hξlow : a ^ 3 / 54002 ≤ ξ := by
    rw [hξdef]
    exact le_trans (div_le_div_of_nonneg_right ha3 (by norm_num)) (costXi_ge hα hα1 hτ0 hr2)
  -- the target exponent is below localXi = ξ/4 ≥ α³τ/216008 ≥ α³η/4320160
  have hS : ξS ≤ localXi η r := by
    rw [show localXi η r = ξ / 4 by rw [hξdef, hτdef]; rfl]
    have h1 : α ^ 3 * τ / 54002 ≤ ξ := by rw [hξdef]; exact costXi_ge hα hα1 hτ0 hr2
    have h2 : α ^ 3 * (η / 20) ≤ α ^ 3 * τ := mul_le_mul_of_nonneg_left hτη (by positivity)
    have e : α ^ 3 * η / 4320160 = α ^ 3 * (η / 20) / 54002 / 4 := by ring
    linarith
  -- the size threshold
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hnpos : 0 < n := by exact_mod_cast hn0
  have hΛx : (4194304 / x) ^ 2048 ≤ Real.log n := by
    have h := (Real.le_log_iff_exp_le hn0).mpr hn
    have e : ((2048 : ℕ) : ℝ) / (α * β * η / 2048) = 4194304 / x := by
      rw [hxdef]; field_simp; norm_num
    rwa [e] at h
  have hΛa : (4096 / a) ^ 64 ≤ Real.log n := by
    have hb1 : 1 ≤ 4194304 / x := by rw [le_div_iff₀ hx0]; linarith
    have h1 : 4096 / a ≤ (4194304 / x) ^ 32 := by
      have h20 : 4096 / a ≤ 81920 / x := by
        rw [div_le_div_iff₀ ha0 hx0]
        have : x ≤ 20 * a := by linarith
        nlinarith
      have h4 : 81920 / x ≤ 4194304 / x := div_le_div_of_nonneg_right (by norm_num) hx0.le
      have h5 : 4194304 / x ≤ (4194304 / x) ^ 32 := le_self_pow₀ hb1 (by norm_num)
      linarith
    calc (4096 / a) ^ 64 ≤ ((4194304 / x) ^ 32) ^ 64 :=
          pow_le_pow_left₀ (by positivity) h1 64
      _ = (4194304 / x) ^ 2048 := by rw [← pow_mul]
      _ ≤ _ := hΛx
  obtain ⟨hroute, hbig, hg, hk, hb2, hg9, hn2⟩ :=
    sparse_conditions hα hβ hβ1 hτ0 hτ1 hadef ha0 ha1 haτ hξlow hr2 hn0 hΛa
  rw [hξdef] at hg hb2 hg9
  have hl := cost_at r hτ0 hb2 hnpos
  have hgr := growth_at hnpos hg9
  rw [hτdef] at hl hgr hroute hbig hg
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hp' : ∀ v : List ι, (R.card : ℝ) - (A.act R v).card ≤
      (n : ℝ) ^ (-2 + localXi η r) * v.length := fun v =>
    (hp v).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn1 (add_le_add_right hS (-2)))
      (Nat.cast_nonneg _))
  obtain ⟨F, hF, hlaw⟩ := sparse_at.{u} (α := α) hβ hη hr0 hd hn2 hl hgr hk hroute hbig hg
    ι A R hc hs hb hR hp'
  exact ⟨F, hF, SparseLaw.mono hlaw
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 hS))
    (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hS))⟩


theorem sparse_explicit_proof : ∃ K : ℕ, 0 < K ∧ SparseExplicit.{u} K := by
  refine ⟨2048, by norm_num, ?_⟩
  intro η α β hα hα1 hβ hβ1 hη hη1 n hn ι _ A R hc hs hb hR hp
  have hS : (α * β * η / ((2048 : ℕ) : ℝ)) ^ 2048 ≤ α ^ 3 * η / 4320160 := by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = α * β * η / ((2048 : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hu]
    have hx1 : α * β * η ≤ 1 := by
      have : α * β ≤ 1 := by nlinarith
      nlinarith [mul_pos hα hβ]
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hu1 : u ≤ 1 := by rw [hu, div_le_one (by norm_num)]; push_cast; linarith
    have h1 : u ^ 2048 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
    have h2 : u ^ 3 = α ^ 3 * (β ^ 3 * η ^ 3) / 8589934592 := by rw [hu]; push_cast; ring
    have h3 : β ^ 3 * η ^ 3 ≤ η := by
      have hb3 : β ^ 3 ≤ 1 := pow_le_one₀ hβ.le hβ1
      have he3 : η ^ 3 ≤ η := by
        calc η ^ 3 ≤ η ^ 1 := pow_le_pow_of_le_one hη.le hη1 (by norm_num)
          _ = η := pow_one η
      calc β ^ 3 * η ^ 3 ≤ 1 * η := mul_le_mul hb3 he3 (by positivity) (by norm_num)
        _ = η := one_mul η
    have h4 : α ^ 3 * (β ^ 3 * η ^ 3) ≤ α ^ 3 * η := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : α ^ 3 * η / 8589934592 ≤ α ^ 3 * η / 4320160 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    calc u ^ 2048 ≤ u ^ 3 := h1
      _ = α ^ 3 * (β ^ 3 * η ^ 3) / 8589934592 := h2
      _ ≤ α ^ 3 * η / 8589934592 := div_le_div_of_nonneg_right h4 (by norm_num)
      _ ≤ α ^ 3 * η / 4320160 := h5
  have hn' : big 2048 (α * β * η / 2048) ≤ n := by
    have e : ((2048 : ℕ) : ℝ) = 2048 := by norm_num
    rw [← e]; exact hn
  exact sparse_general η α β hα hα1 hβ hβ1 hη hη1 n hn' hS ι A R hc hs hb hR hp

/-- Proof of the interface `SparseExplicitLinear` (`Cerny/Effective/Interfaces.lean`) with `K = 2048`. -/
theorem sparse_explicit_linear : ∃ K : ℕ, 0 < K ∧ SparseExplicitLinear.{u} K := by
  refine ⟨2048, by norm_num, ?_⟩
  intro η α β hα hα1 hβ hβ1 hη hη1 n hn ι _ A R hc hs hb hR hp
  have hS : η * (α * β / ((2048 : ℕ) : ℝ)) ^ 2048 ≤ α ^ 3 * η / 4320160 := by
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = α * β / ((2048 : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hu]
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hu1 : u ≤ 1 := by
      rw [hu, div_le_one (by norm_num)]; push_cast; nlinarith
    have h1 : u ^ 2048 ≤ u ^ 3 := pow_le_pow_of_le_one hu0 hu1 (by norm_num)
    have h2 : u ^ 3 = α ^ 3 * β ^ 3 / 8589934592 := by rw [hu]; push_cast; ring
    have h3 : α ^ 3 * β ^ 3 ≤ α ^ 3 := by
      have hb3 : β ^ 3 ≤ 1 := pow_le_one₀ hβ.le hβ1
      calc α ^ 3 * β ^ 3 ≤ α ^ 3 * 1 := mul_le_mul_of_nonneg_left hb3 (by positivity)
        _ = α ^ 3 := mul_one _
    have h4 : u ^ 2048 ≤ α ^ 3 / 4320160 := by
      calc u ^ 2048 ≤ u ^ 3 := h1
        _ = α ^ 3 * β ^ 3 / 8589934592 := h2
        _ ≤ α ^ 3 / 8589934592 := div_le_div_of_nonneg_right h3 (by norm_num)
        _ ≤ α ^ 3 / 4320160 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    calc η * u ^ 2048 ≤ η * (α ^ 3 / 4320160) := mul_le_mul_of_nonneg_left h4 hη.le
      _ = α ^ 3 * η / 4320160 := by ring
  have hn' : big 2048 (α * β * η / 2048) ≤ n := by
    have e : ((2048 : ℕ) : ℝ) = 2048 := by norm_num
    rw [← e]; exact hn
  exact sparse_general η α β hα hα1 hβ hβ1 hη hη1 n hn' hS ι A R hc hs hb hR hp

end Cerny.Effective.B
