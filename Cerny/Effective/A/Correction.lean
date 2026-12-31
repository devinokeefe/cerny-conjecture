module

public import Cerny.Effective.A.Arith
public import Cerny.Effective.Cores
public import Cerny.Effective.Vendor.A.CorrectionBound

/-!
# The correction half of Case B with explicit constants

`correction_bound_at` is `Cerny.Effective.correction_bound_explicit` with `K = 64 K_F + 64`, where
`K_F` is the constant of `fans_explicit`. It applies `Cerny.Effective.correctionBound_at`, the
single-size copy of `Cerny.correctionBound`.

Every size condition of the copy has the form `exp M ≤ n^s` with `s ≥ ξ/2^21` and
`M ≤ 2^29/ξ^3`, where `ξ = seedFan K_F α β θmin` is the fan exponent. So all of them follow
from `big K η ≤ n` once `η ≤ ξ^4/2^50`, and this holds for `η ≤ (α β θmin / K)^K`.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny Cerny.Margin Cerny.Effective Cerny.Effective.Chart Cerny.Effective.Margin

universe u

theorem accumulated_le {H M : ℝ} (hH : 1 ≤ H) (hM : 0 ≤ M) (l : ℕ) :
    Code.accumulated H M l ≤ l * M * H ^ l := by
  induction l with
  | zero => simp [Code.accumulated]
  | succ l ih =>
    simp only [Code.accumulated]
    have h1 : 1 ≤ H ^ (l + 1) := one_le_pow₀ hH
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    calc M + H * Code.accumulated H M l ≤ M + H * (l * M * H ^ l) := by
          gcongr
      _ = M + l * M * H ^ (l + 1) := by ring
      _ ≤ M * H ^ (l + 1) + l * M * H ^ (l + 1) := by nlinarith
      _ = ((l + 1 : ℕ) : ℝ) * M * H ^ (l + 1) := by push_cast; ring

theorem accumulated_le_exp {H M : ℝ} (hH : 1 ≤ H) (hM : 0 ≤ M) (l : ℕ) :
    Code.accumulated H M l ≤ Real.exp (l + M + l * H) := by
  refine (accumulated_le hH hM l).trans ?_
  have h1 : (l : ℝ) ≤ Real.exp l := le_exp_self _
  have h2 : M ≤ Real.exp M := le_exp_self _
  have h3 : H ^ l ≤ Real.exp (l * H) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (le_exp_self H) l
  rw [Real.exp_add, Real.exp_add]
  have := Real.exp_pos (l : ℝ)
  gcongr

theorem stableExp_ge {δ θ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ) :
    θ * δ / 390 ≤ stableExp δ θ := by
  unfold stableExp stableCount
  have h1 : (⌊128 / δ⌋₊ : ℝ) ≤ 128 / δ := Nat.floor_le (by positivity)
  have h2 : δ * (⌊128 / δ⌋₊ : ℝ) ≤ 128 := by
    rw [le_div_iff₀ hδ] at h1; linarith
  push_cast
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem ledgerCount_le {e ξ θ₀ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (he : ξ / 39 ≤ e)
    (h₀ : ξ ≤ θ₀) : (ledgerCount e ξ θ₀ : ℝ) ≤ 2 ^ 21 / ξ := by
  have he0 : 0 < e := lt_of_lt_of_le (by positivity) he
  have hm : max (max 4096 (1000 / e)) (max (4000 / ξ) (16000 / θ₀)) ≤ 39000 / ξ := by
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · rw [le_div_iff₀ hξ]; nlinarith
    · rw [div_le_div_iff₀ he0 hξ]; nlinarith
    · exact div_le_div_of_nonneg_right (by norm_num) hξ.le
    · rw [div_le_div_iff₀ (by linarith) hξ]; nlinarith
  have h0 : (0 : ℝ) ≤ max (max 4096 (1000 / e)) (max (4000 / ξ) (16000 / θ₀)) :=
    le_trans (by norm_num) (le_max_left _ _ |>.trans (le_max_left _ _))
  unfold ledgerCount
  push_cast
  have hf := (Nat.floor_le h0).trans hm
  have : 39000 / ξ + 1 ≤ 2 ^ 21 / ξ := by
    rw [div_add_one hξ.ne', div_le_div_iff_of_pos_right hξ]; linarith
  linarith

/-- The polynomial `(α β θ / K)^K` with `K = 64 K_F + 64` is below `ξ^4/2^50`. -/
theorem poly_le_seedFan {KF : ℕ} (hKF : 0 < KF) {α β θ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    (α * β * θ / ((64 * KF + 64 : ℕ) : ℝ)) ^ (64 * KF + 64) ≤
      seedFan KF α β θ ^ 4 / 2 ^ 50 := by
  set K := 64 * KF + 64 with hK
  set y := α * β * (θ / 32) / KF with hy
  set z := α * β * θ / (K : ℝ) with hz
  have hKF1 : (1 : ℝ) ≤ KF := by exact_mod_cast hKF
  have hx0 : 0 < α * β * θ := by positivity
  have hx1 : α * β * θ ≤ 1 := by
    have : α * β ≤ 1 := by nlinarith
    nlinarith
  have hKr : (K : ℝ) = 64 * KF + 64 := by rw [hK]; push_cast; ring
  have hz0 : 0 < z := by rw [hz]; positivity
  have hzy : z ≤ y := by
    rw [hz, hy, div_le_div_iff₀ (by rw [hKr]; positivity) (by positivity)]
    rw [hKr]; nlinarith
  have hz2 : z ≤ 1 / 2 := by
    rw [hz, div_le_iff₀ (by rw [hKr]; positivity), hKr]; nlinarith
  have hsplit : K = 4 * KF + 50 + (60 * KF + 14) := by rw [hK]; ring
  have e4 : seedFan KF α β θ ^ 4 = y ^ (4 * KF) := by
    unfold seedFan; rw [← pow_mul, mul_comm KF 4]
  rw [e4, hsplit, pow_add, pow_add]
  have h1 : z ^ (4 * KF) ≤ y ^ (4 * KF) := pow_le_pow_left₀ hz0.le hzy _
  have h2 : z ^ 50 ≤ (1 / 2) ^ 50 := pow_le_pow_left₀ hz0.le hz2 _
  have h3 : z ^ (60 * KF + 14) ≤ 1 := pow_le_one₀ hz0.le (by linarith)
  have p1 : 0 ≤ z ^ (4 * KF) := by positivity
  have p2 : 0 ≤ z ^ 50 := by positivity
  have p3 : 0 ≤ z ^ (60 * KF + 14) := by positivity
  calc z ^ (4 * KF) * z ^ 50 * z ^ (60 * KF + 14) ≤ z ^ (4 * KF) * z ^ 50 * 1 := by gcongr
    _ ≤ y ^ (4 * KF) * (1 / 2) ^ 50 * 1 := by gcongr
    _ = y ^ (4 * KF) / 2 ^ 50 := by ring

/-- The comparisons of the fan exponent `ξ = seedFan KF α β θ₀` used for the thresholds. -/
theorem seedFan_facts {KF : ℕ} (hKF : 0 < KF) {α β θ₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (h₀ : 0 < θ₀) (h₀1 : θ₀ ≤ 1) :
    0 < seedFan KF α β θ₀ ∧ seedFan KF α β θ₀ ≤ 1 ∧ seedFan KF α β θ₀ ≤ α ∧
      32 * seedFan KF α β θ₀ ≤ θ₀ ∧ seedFan KF α β θ₀ ≤ α * θ₀ / 32 ∧
      (KF : ℝ) / α ≤ 1 / (32 * seedFan KF α β θ₀) ∧
      seedFan KF α β θ₀ ≤ α * β * (θ₀ / 32) / KF ∧ α * β * (θ₀ / 32) / KF ≤ 1 := by
  have hKF1 : (1 : ℝ) ≤ KF := by exact_mod_cast hKF
  set y := α * β * (θ₀ / 32) / KF with hy
  set ξ := seedFan KF α β θ₀ with hξ_def
  have hξ : 0 < ξ := seedFan_pos hKF hα hβ h₀
  have hy0 : 0 < y := by rw [hy]; positivity
  have hαθ : α * θ₀ ≤ α := mul_le_of_le_one_right hα.le h₀1
  have hαθ' : α * θ₀ ≤ θ₀ := mul_le_of_le_one_left h₀.le hα1
  have hαβθ : α * β * θ₀ ≤ α * θ₀ := by gcongr; exact mul_le_of_le_one_right hα.le hβ1
  have hyα : y ≤ α * θ₀ / 32 := by
    rw [hy, div_le_iff₀ (by positivity)]
    have h2 : α * θ₀ / 32 ≤ α * θ₀ / 32 * KF := le_mul_of_one_le_right (by positivity) hKF1
    linarith only [h2, hαβθ]
  have hy1 : y ≤ 1 := hyα.trans (by linarith only [hαθ, hα1])
  have hξy : ξ ≤ y := by
    rw [hξ_def]; unfold seedFan; exact pow_le_self_of_le_one hy0.le hy1 hKF
  have hξθα : ξ ≤ α * θ₀ / 32 := hξy.trans hyα
  refine ⟨hξ, ?_, ?_, ?_, hξθα, ?_, hξy, hy1⟩
  · linarith only [hξθα, hαθ, hα1]
  · linarith only [hξθα, hαθ, hα.le]
  · linarith only [hξθα, hαθ']
  · rw [div_le_div_iff₀ hα (by positivity)]
    have h1 : ξ * KF ≤ α * β * (θ₀ / 32) := by
      have := mul_le_mul_of_nonneg_right hξy (show (0 : ℝ) ≤ KF by positivity)
      rwa [hy, div_mul_cancel₀ _ (by positivity)] at this
    have h3 : (KF : ℝ) * (32 * ξ) = 32 * (ξ * KF) := by ring
    rw [h3]; linarith only [h1, hαβθ, hαθ]

theorem div_le_xi3 {ξ c : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hc' : c ≤ 2 ^ 29) :
    c / ξ ≤ 2 ^ 29 / ξ ^ 3 := by
  rw [div_le_div_iff₀ hξ (by positivity)]
  have h3 := pow_le_self_of_le_one hξ.le hξ1 (show 1 ≤ 3 by norm_num)
  have := mul_le_mul hc' h3 (by positivity) (by norm_num)
  linarith only [this]

theorem div_sq_le_xi3 {ξ c : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hc' : c ≤ 2 ^ 29) :
    c / ξ ^ 2 ≤ 2 ^ 29 / ξ ^ 3 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : ξ ^ 3 ≤ ξ ^ 2 := pow_le_pow_of_le_one hξ.le hξ1 (by norm_num)
  have := mul_le_mul hc' h3 (by positivity) (by norm_num)
  linarith only [this]

/-- The exponent of `2^(controlCount α) (1 + 2/(α²/100))`. -/
theorem rare_le {α ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hξα : ξ ≤ α) :
    (2 : ℝ) ^ controlCount α * (1 + 2 / (α / 100 * α)) ≤ Real.exp (2 ^ 29 / ξ ^ 3) := by
  have hα : 0 < α := hξ.trans_le hξα
  have hc : (controlCount α : ℝ) ≤ 400 / α + 1 := by
    unfold controlCount
    have h1 : (⌊4 / (α / 100)⌋₊ : ℝ) ≤ 4 / (α / 100) := Nat.floor_le (by positivity)
    have h2 : 4 / (α / 100) = 400 / α := by field_simp; norm_num
    push_cast; linarith only [h1, h2]
  have h2 : 2 / (α / 100 * α) = 200 / α ^ 2 := by field_simp; norm_num
  have h1 : 400 / α ≤ 400 / ξ := div_le_div_of_nonneg_left (by norm_num) hξ hξα
  have h3 : 200 / α ^ 2 ≤ 200 / ξ ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hξ.le hξα 2)
  have h4 : (1 : ℝ) ≤ 1 / ξ := by rw [le_div_iff₀ hξ]; linarith only [hξ1]
  have h5 : (401 : ℝ) / ξ ≤ 401 / ξ ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_self_of_le_one hξ.le hξ1 (by norm_num))
  have h6 := div_sq_le_xi3 (c := 601) hξ hξ1 (by norm_num)
  have h7 : (401 : ℝ) / ξ = 400 / ξ + 1 / ξ := by ring
  have h8 : (601 : ℝ) / ξ ^ 2 = 401 / ξ ^ 2 + 200 / ξ ^ 2 := by ring
  have hs : 2 ^ 29 / ξ ^ 3 ≥ (400 / α + 1) + 200 / α ^ 2 := by
    linarith only [h1, h3, h4, h5, h6, h7, h8]
  have h8 : (2 : ℝ) ^ controlCount α ≤ Real.exp (400 / α + 1) :=
    (two_pow_le_exp _).trans (Real.exp_le_exp.mpr hc)
  have h9 : 1 + 2 / (α / 100 * α) ≤ Real.exp (200 / α ^ 2) := by
    rw [h2]; linarith only [Real.add_one_le_exp (200 / α ^ 2)]
  calc (2 : ℝ) ^ controlCount α * (1 + 2 / (α / 100 * α))
      ≤ Real.exp (400 / α + 1) * Real.exp (200 / α ^ 2) :=
        mul_le_mul h8 h9 (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((400 / α + 1) + 200 / α ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (2 ^ 29 / ξ ^ 3) := Real.exp_le_exp.mpr hs

/-- The exponent of the accumulated error bound of the ledger. -/
theorem acc_exponent_le {N C ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hN : N ≤ 2 ^ 21 / ξ) (hC0 : 0 ≤ C) (hC : C ≤ 34 / ξ ^ 2) :
    N + 2 * C + N * (1 + 2 * C) ≤ 2 ^ 29 / ξ ^ 3 := by
  have hNξ : N * ξ ≤ 2 ^ 21 := by rw [le_div_iff₀ hξ] at hN; linarith only [hN]
  have hCξ : C * ξ ^ 2 ≤ 34 := by rw [le_div_iff₀ (by positivity)] at hC; linarith only [hC]
  rw [le_div_iff₀ (by positivity)]
  have e1 : (N + 2 * C + N * (1 + 2 * C)) * ξ ^ 3 =
      2 * (N * ξ) * ξ ^ 2 + 2 * (C * ξ ^ 2) * ξ + 2 * (N * ξ) * (C * ξ ^ 2) := by ring
  rw [e1]
  have hξ2' : ξ ^ 2 ≤ 1 := pow_le_one₀ hξ.le hξ1
  have t1 : (N * ξ) * ξ ^ 2 ≤ 2 ^ 21 * 1 := mul_le_mul hNξ hξ2' (by positivity) (by norm_num)
  have t2 : (C * ξ ^ 2) * ξ ≤ 34 * 1 := mul_le_mul hCξ hξ1 hξ.le (by norm_num)
  have t3 : (N * ξ) * (C * ξ ^ 2) ≤ 2 ^ 21 * 34 :=
    mul_le_mul hNξ hCξ (by positivity) (by norm_num)
  linarith only [t1, t2, t3]

/-- The size conditions of `Cerny.Effective.Chart.seed_at` and `Cerny.Effective.Local.local_seed_at`,
with the ledger of `Cerny.Effective.Margin.ledger_at`, at one size `n`. -/
structure SeedSizes (KF : ℕ) (α β θ₀ : ℝ) (n : ℕ) : Prop where
  n2 : 2 ≤ n
  sbig : 22 ≤ (n : ℝ) ^ (stableExp α θ₀ / 2)
  idx : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (stableExp α θ₀ / 2) ∧ n ≤ 2 ^ (2 ^ i)
  big32 : 32 < (n : ℝ) ^ (θ₀ / 16 / 2)
  gcost : (growthSteps θ₀ : ℝ) ≤ (n : ℝ) ^ (θ₀ / 16 / 2)
  gain : 2 / α ≤ (n : ℝ) ^ (θ₀ / 16 / 2)
  idx3 : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (stableExp α θ₀ / 3) ∧ n ≤ 2 ^ (2 ^ i)
  cbig : 6 ≤ (n : ℝ) ^ (stableExp α θ₀ / 3)
  large : 1 / α < (n : ℝ) ^ (stableExp α θ₀ / 3)
  ratio : 2 * (443 + 2 / α) ≤ (n : ℝ) ^ (stableExp α θ₀ / 3)
  rare : (2 : ℝ) ^ controlCount α * (1 + 2 / (α / 100 * α)) ≤ (n : ℝ) ^ (stableExp α θ₀ / 3)
  tcost : 400 / α ≤ (n : ℝ) ^ θ₀
  fan : big KF (α * β * (θ₀ / 32) / KF) ≤ n
  scale : Real.exp 1 * (⌈(KF : ℝ) / α⌉₊ : ℕ) ≤ (n : ℝ) ^ (seedFan KF α β θ₀ / 2)
  sb : 32 < (n : ℝ) ^ (θ₀ / 32)
  ledger : Ledger ((n:ℝ) ^ (1 / (ledgerCount (stableExp α θ₀ / 3) (seedFan KF α β θ₀) θ₀ : ℝ)))
      α (stableExp α θ₀ / 3) (seedFan KF α β θ₀) θ₀
      (ledgerCount (stableExp α θ₀ / 3) (seedFan KF α β θ₀) θ₀) n (ledgerCut α)
  /-- The allowed price exponents: every `η ≤ ξ/2^21/6` is below `θ₀` and `1/N`. -/
  room : ∀ η : ℝ, η ≤ seedFan KF α β θ₀ / 2 ^ 21 / 6 →
    η ≤ θ₀ ∧ η ≤ 1 / (ledgerCount (stableExp α θ₀ / 3) (seedFan KF α β θ₀) θ₀ : ℝ)

/-- All size conditions of the seed and the ledger follow from `big K ε ≤ n` once
`ε ≤ ξ^4/2^50`, where `ξ = seedFan KF α β θ₀`. -/
theorem seedSizes_of_big {KF K : ℕ} (hKF : 0 < KF) (hK2 : 2 ≤ K) (hKK : KF ≤ K)
    {α β θ₀ ε : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (h₀ : 0 < θ₀)
    (ht : θ₀ ≤ 1 / 100000) (hε : 0 < ε) (hkey : ε ≤ seedFan KF α β θ₀ ^ 4 / 2 ^ 50) {n : ℕ}
    (hn : big K ε ≤ n) : SeedSizes KF α β θ₀ n := by
  have h₀1 : θ₀ ≤ 1 := by linarith only [ht]
  obtain ⟨hξ, hξ1, hξα, hξθ, hξθα, hKFξ, hξy, hy1⟩ := seedFan_facts hKF hα hα1 hβ hβ1 h₀ h₀1
  set ξ := seedFan KF α β θ₀ with hξ_def
  have hξ4' : ξ ^ 4 ≤ ξ := pow_le_self_of_le_one hξ.le hξ1 (by norm_num)
  have hξ4 : ξ ^ 4 / 2 ^ 50 ≤ ξ / 2 ^ 21 / 6 := by
    rw [div_div, div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [hξ4', hξ]
  have hη21 : ε ≤ ξ / 2 ^ 21 / 6 := hkey.trans hξ4
  have hη1 : ε ≤ 1 := by linarith only [hη21, hξ1]
  have E : ∀ s M : ℝ, ξ / 2 ^ 21 ≤ s → M ≤ 2 ^ 29 / ξ ^ 3 → Real.exp M ≤ (n : ℝ) ^ s := by
    intro s M hs hM
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
    apply exp_le_rpow_of_big (K := K) (by omega) hε hη1 hs0 _ hn
    rcases le_or_gt M 0 with hM0 | hM0
    · nlinarith only [hM0, hε, hs0]
    calc ε * M ≤ ξ ^ 4 / 2 ^ 50 * (2 ^ 29 / ξ ^ 3) := by gcongr
      _ = ξ / 2 ^ 21 := by field_simp
      _ ≤ s := hs
  have Lg : ∀ s : ℝ, ξ / 2 ^ 21 ≤ s → s ≤ 1 → 6 * Real.log n < (n : ℝ) ^ s := by
    intro s hs hs1
    apply log_lt_rpow_of_big_le (K := K) hK2 hε
      (lt_of_lt_of_le (by positivity) hs) hs1 (by norm_num) _ hn
    linarith only [hη21, hs]
  have C : ∀ c s : ℝ, c ≤ 2 ^ 29 → ξ / 2 ^ 21 ≤ s → c ≤ (n : ℝ) ^ s := fun c s hc hs =>
    (le_exp_self c).trans (E s c hs
      (hc.trans (le_div_self (by norm_num) (by positivity) (pow_le_one₀ hξ.le hξ1))))
  have Ca : ∀ c s : ℝ, 0 ≤ c → c ≤ 2 ^ 29 → ξ / 2 ^ 21 ≤ s → c / α ≤ (n : ℝ) ^ s :=
    fun c s hc hc' hs => (le_exp_self _).trans (E s (c / α) hs
      ((div_le_div_of_nonneg_left hc hξ hξα).trans (div_le_xi3 hξ hξ1 hc')))
  -- the exponents
  have hst : α * θ₀ / 390 ≤ stableExp α θ₀ := by
    have := stableExp_ge hα hα1 h₀; rwa [mul_comm θ₀ α] at this
  have hξ21 : ξ / 2 ^ 21 ≤ ξ / 64 :=
    div_le_div_of_nonneg_left hξ.le (by norm_num) (by norm_num)
  have hst2 : ξ / 2 ^ 21 ≤ stableExp α θ₀ / 2 := by linarith only [hst, hξ21, hξθα]
  have hst3 : ξ / 2 ^ 21 ≤ stableExp α θ₀ / 3 := by linarith only [hst, hξ21, hξθα]
  have hst1 : stableExp α θ₀ ≤ 1 := (stableExp_le h₀).trans (by linarith only [ht])
  have hθs : ξ / 2 ^ 21 ≤ θ₀ / 16 / 2 := by linarith only [hξ21, hξθ, hξ]
  have hθs' : ξ / 2 ^ 21 ≤ θ₀ / 32 := by linarith only [hξ21, hξθ, hξ]
  have hθs'' : ξ / 2 ^ 21 ≤ θ₀ := by linarith only [hξ21, hξθ, hξ]
  have hξs : ξ / 2 ^ 21 ≤ ξ / 2 := div_le_div_of_nonneg_left hξ.le (by norm_num) (by norm_num)
  have hs1 : ξ / 2 ^ 21 ≤ 1 := by linarith only [hξ21, hξ1]
  -- small sizes
  have hn3 : 3 ≤ n := by
    have h3 := C 3 1 (by norm_num) hs1
    rw [Real.rpow_one] at h3
    exact_mod_cast h3
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 < n := by omega
  -- the ledger
  set e := stableExp α θ₀ / 3 with he_def
  have he0 : 0 < e := by have := stableExp_pos (δ := α) h₀; rw [he_def]; positivity
  have heξ : ξ / 39 ≤ e := by
    have := mul_pos hα h₀; rw [he_def]; linarith only [hst, hξθα, this]
  set N := ledgerCount e ξ θ₀ with hN_def
  have hN : (N : ℝ) ≤ 2 ^ 21 / ξ := ledgerCount_le hξ hξ1 heξ (by linarith only [hξθ, hξ])
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := by rw [hN_def]; unfold ledgerCount; omega
    exact_mod_cast this
  have hNs : ξ / 2 ^ 21 ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith only [hN1])]
    rw [le_div_iff₀ hξ] at hN; linarith only [hN]
  have hcut : (ledgerCut α : ℝ) ≤ 17 / α := by
    unfold ledgerCut
    have h1 : (⌊16 / α⌋₊ : ℝ) ≤ 16 / α := Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith only [hα1]
    have h3 : (17 : ℝ) / α = 16 / α + 1 / α := by ring
    push_cast
    linarith only [h1, h2, h3]
  set Cc := (ledgerCut α : ℝ) * (2 / α) with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  have hCcξ : Cc ≤ 34 / ξ ^ 2 := by
    have h1 : (ledgerCut α : ℝ) ≤ 17 / ξ := hcut.trans (div_le_div_of_nonneg_left (by norm_num) hξ hξα)
    have h2 : 2 / α ≤ 2 / ξ := div_le_div_of_nonneg_left (by norm_num) hξ hξα
    calc Cc ≤ (17 / ξ) * (2 / ξ) := by
          rw [hCc]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 34 / ξ ^ 2 := by ring
  have hacc : Code.accumulated (1 + 2 * Cc) (2 * Cc) N ≤ (n : ℝ) ^ (1 / (N : ℝ)) :=
    (accumulated_le_exp (by linarith only [hCc0]) (by linarith only [hCc0]) N).trans
      (E _ _ hNs (acc_exponent_le hξ hξ1 hN hCc0 hCcξ))
  have hNM : (N : ℝ) ≤ 2 ^ 29 / ξ ^ 3 := hN.trans (div_le_xi3 hξ hξ1 (by norm_num))
  have hl1 : (N : ℝ) ≤ (n : ℝ) ^ (1 / (N : ℝ)) := (le_exp_self _).trans (E _ _ hNs hNM)
  have hl2 : (ledgerCut α : ℝ) ≤ (n : ℝ) ^ (1 / (N : ℝ)) :=
    hcut.trans (Ca 17 _ (by norm_num) (by norm_num) hNs)
  have hl3 : 100 / α ≤ (n : ℝ) ^ (1 / (N : ℝ)) := Ca 100 _ (by norm_num) (by norm_num) hNs
  have hz := ledger_at hα he0 hξ h₀ hl1 hl2 hl3 hacc hn1
  -- the size conditions of the seed
  have hsbig := C 22 _ (by norm_num) hst2
  have hidx := exists_double_index hn3 (Lg _ hst2 (by linarith only [hst1]))
  have hbig : 32 < (n : ℝ) ^ (θ₀ / 16 / 2) :=
    lt_of_lt_of_le (by norm_num) (C 33 _ (by norm_num) hθs)
  have hcost : (growthSteps θ₀ : ℝ) ≤ (n : ℝ) ^ (θ₀ / 16 / 2) := by
    refine le_trans ?_ ((le_exp_self _).trans (E _ (385 / ξ) hθs
      (div_le_xi3 hξ hξ1 (by norm_num))))
    unfold growthSteps
    have h1 : (⌊24 / (θ₀ / 16)⌋₊ : ℝ) ≤ 24 / (θ₀ / 16) := Nat.floor_le (by positivity)
    have h2 : 24 / (θ₀ / 16) = 384 / θ₀ := by field_simp; norm_num
    have h3 : 384 / θ₀ ≤ 384 / ξ :=
      div_le_div_of_nonneg_left (by norm_num) hξ (by linarith only [hξθ, hξ])
    have h4 : 1 ≤ 1 / ξ := by rw [le_div_iff₀ hξ]; linarith only [hξ1]
    have h5 : (385 : ℝ) / ξ = 384 / ξ + 1 / ξ := by ring
    push_cast
    linarith only [h1, h2, h3, h4, h5]
  have hgain := Ca 2 _ (by norm_num) (by norm_num) hθs
  have hi := exists_double_index hn3 (Lg _ hst3 (by linarith only [hst1, he_def]))
  have hcbig := C 6 _ (by norm_num) hst3
  have hlarge : 1 / α < (n : ℝ) ^ (stableExp α θ₀ / 3) :=
    lt_of_lt_of_le (div_lt_div_of_pos_right (by norm_num) hα)
      (Ca 2 _ (by norm_num) (by norm_num) hst3)
  have hratio : 2 * (443 + 2 / α) ≤ (n : ℝ) ^ (stableExp α θ₀ / 3) := by
    refine le_trans ?_ (Ca 890 _ (by norm_num) (by norm_num) hst3)
    have h2 : (1 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith only [hα1]
    have h3 : (890 : ℝ) / α = 886 * (1 / α) + 4 / α := by ring
    have h4 : (2 : ℝ) * (443 + 2 / α) = 886 + 4 / α := by ring
    linarith only [h2, h3, h4]
  have hrare : (2 : ℝ) ^ controlCount α * (1 + 2 / (α / 100 * α)) ≤
      (n : ℝ) ^ (stableExp α θ₀ / 3) :=
    (rare_le hξ hξ1 hξα).trans (E _ _ hst3 le_rfl)
  have htcost := Ca 400 _ (by norm_num) (by norm_num) hθs''
  have hfan : big KF (α * β * (θ₀ / 32) / KF) ≤ n := by
    have : ε ≤ α * β * (θ₀ / 32) / KF := by linarith only [hη21, hξy, hξ]
    exact (big_le_big hKF hKK hε this hy1).trans hn
  have hscale : Real.exp 1 * (⌈(KF : ℝ) / α⌉₊ : ℕ) ≤ (n : ℝ) ^ (seedFan KF α β θ₀ / 2) := by
    have h1 : ((⌈(KF : ℝ) / α⌉₊ : ℕ) : ℝ) ≤ Real.exp (KF / α) :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans (Real.add_one_le_exp _)
    have h2 : 1 + 1 / (32 * ξ) ≤ 2 / ξ := by
      have h3 : (1 : ℝ) ≤ 1 / ξ := by rw [le_div_iff₀ hξ]; linarith only [hξ1]
      have h4 : 1 / (32 * ξ) ≤ 1 / ξ :=
        div_le_div_of_nonneg_left (by norm_num) hξ (by linarith only [hξ])
      have h5 : (2 : ℝ) / ξ = 1 / ξ + 1 / ξ := by ring
      linarith only [h3, h4, h5]
    refine le_trans ?_ (E _ (1 + 1 / (32 * ξ)) hξs (h2.trans (div_le_xi3 hξ hξ1 (by norm_num))))
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (h1.trans (Real.exp_le_exp.mpr hKFξ)) (Real.exp_pos _).le
  have hsb : 32 < (n : ℝ) ^ (θ₀ / 32) :=
    lt_of_lt_of_le (by norm_num) (C 33 _ (by norm_num) hθs')
  refine ⟨hn2, hsbig, hidx, hbig, hcost, hgain, hi, hcbig, hlarge, hratio, hrare, htcost, hfan,
    hscale, hsb, hz, fun η' hη' => ⟨?_, ?_⟩⟩
  · linarith only [hη', hθs'', hξ]
  · linarith only [hη', hNs, hξ]

theorem correction_bound_at {KF : ℕ} (hKF : 0 < KF) (hF : FansExplicit.{u} KF) :
    ∀ α β θmin : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 → 0 < θmin → θmin ≤ 1 →
      ∀ η : ℝ, 0 < η → η ≤ (α * β * θmin / ((64 * KF + 64 : ℕ) : ℝ)) ^ (64 * KF + 64) →
        ∀ n : ℕ, big (64 * KF + 64) η ≤ n → ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n))
          (P : ℝ) (w : List ι), A.PhaseInput α β η P w →
            ∀ θ, θmin ≤ θ → θ < 1 / 100000 → A.LowGrowthAt θ → False := by
  intro α β θ₀ hα hα1 hβ hβ1 h₀ h₀1 η hη hηle n hn
  by_cases ht : θ₀ ≤ 1 / 100000
  swap
  · intro ι _ A P w h θ hθ hθ' _
    exact ht (hθ.trans hθ'.le)
  have hkey := hηle.trans (poly_le_seedFan hKF hα hα1 hβ hβ1 h₀ h₀1)
  have S := seedSizes_of_big hKF (by omega) (by omega) hα hα1 hβ hβ1 h₀ ht hη hkey hn
  have hξ := seedFan_pos hKF hα hβ h₀
  have hξ1 := (seedFan_facts hKF hα hα1 hβ hβ1 h₀ h₀1).2.1
  have hroom : η ≤ seedFan KF α β θ₀ / 2 ^ 21 / 6 := by
    refine hkey.trans ?_
    have := pow_le_self_of_le_one hξ.le hξ1 (show 1 ≤ 4 by norm_num)
    rw [div_div, div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith only [this, hξ]
  obtain ⟨hu, hv⟩ := S.room η hroom
  intro ι _ A P w h θ hθ hθ' hg
  exact correctionBound_at.{u} hKF hF hα hα1 hβ hβ1 h₀ ht hu hv S.n2 S.sbig S.idx S.big32 S.gcost
    S.gain S.idx3 S.cbig S.large S.ratio S.rare S.tcost S.fan S.scale S.sb S.ledger ι A P w h θ hθ
    hθ' hg

end Cerny.Effective
