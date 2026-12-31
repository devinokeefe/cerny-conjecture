module

public import Cerny.Main
public import Cerny.Effective.Vendor.C2.AnchorAt
public import Cerny.Effective.C2.GaugeC2

/-!
# The first chart above one threshold

`chart_one` with its size conditions derived from `big (K + 96) (h^2) ≤ n`, where `K` is the
constant of `LocalDropExplicit` and `h ≤ ρ = expo K α · expo K β` is the grid exponent.
-/

@[expose] public section

namespace Cerny.Effective.C2

open Cerny Cerny.Scale Cerny.Effective Cerny.Effective.Scale Real

universe u

variable {n : ℕ} {ι : Type u}

/-- `Cerny.Scale.eventually_route_short` at one size. -/
theorem route_short_at {b : ℝ} (hb : 0 < b) (hn : 1 ≤ n) (h13 : 13 ≤ (n:ℝ) ^ (b / 2))
    (hidx : 2 * (Real.log n / Real.log 2) ≤ (n:ℝ) ^ (b / 2)) :
    13 * Nat.clog 2 n * n ^ 2 ≤ powerBudget n (2 + b) := by
  obtain ⟨i, hi, ht⟩ := iteration_index_at (by positivity) hn hidx
  have hc : (Nat.clog 2 n : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast Nat.clog_le_of_le_pow ht
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul h13 (hc.trans hi) (by positivity) (by positivity)) (sq_nonneg _)).trans_eq ?_
  rw [← Real.rpow_add hp, add_halves, ← Real.rpow_two, ← Real.rpow_add hp, add_comm b]

theorem geomA_ge {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) : h ^ 2 / 24 ≤ geomA h := by
  unfold geomA geomK
  have hk : ((⌊1 / (h / 4)⌋₊ : ℕ) : ℝ) ≤ 4 / h := by
    calc ((⌊1 / (h / 4)⌋₊ : ℕ) : ℝ) ≤ 1 / (h / 4) := Nat.floor_le (by positivity)
      _ = 4 / h := by field_simp
  have h1 : (1 : ℝ) ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
  push_cast
  rw [le_div_iff₀ (by positivity)]
  have : (4 : ℝ) / h + 1 + 1 ≤ 6 / h := by
    have : (6 : ℝ) / h = 4 / h + 2 * (1 / h) := by ring
    linarith
  have h2 : (h ^ 2 / 24) * (((⌊1 / (h / 4)⌋₊ : ℕ) : ℝ) + 1 + 1) ≤ (h ^ 2 / 24) * (6 / h) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : (h ^ 2 / 24) * (6 / h) = h / 4 := by field_simp; ring
  linarith

theorem expo_le_self {K : ℕ} (hK : 1 ≤ K) {ζ : ℝ} (hζ : 0 < ζ) : expo K ζ ≤ ζ := by
  unfold expo
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : Real.exp (-((K : ℝ) / ζ)) ≤ Real.exp (-(1 / ζ)) := by
    apply Real.exp_le_exp.mpr
    have : 1 / ζ ≤ K / ζ := div_le_div_of_nonneg_right hK1 hζ.le
    linarith
  have h2 : 1 / ζ ≤ Real.exp (1 / ζ) := by linarith [Real.add_one_le_exp (1 / ζ)]
  have h3 : Real.exp (-(1 / ζ)) ≤ ζ := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hζ, ← one_div]; exact h2
  linarith

/-- `chart_one` above `big (K + 96) (h^2)`. -/
theorem chart_gauge {K : ℕ} (hK : LocalDropExplicit.{u} K) (hK1 : 1 ≤ K) {α β p ε₀ h : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    [Fintype ι] (A : DFA ι (Fin n))
    (hc : A.StronglyConnected) (hs : A.Synchronizing) (hcong : A.LargeCongruences β)
    (hh : 0 < h) (hhρ : h ≤ expo K α * expo K β) (hhε : h ≤ ε₀ / 4)
    (hhp : 2 + h ≤ p - ε₀ / 4)
    (hfloor : α * n ≤ (A.minRank (powerBudget n (2 + h)) : ℝ))
    (hcoarse : 64 * (A.rankR (powerBudget n (2 + h / 4)) -
        A.rankR (powerBudget n (p - ε₀ / 4))) ≤ A.rankR (powerBudget n (p - ε₀ / 4)) / 2)
    (hn : big (K + 96) (h ^ 2) ≤ n) :
    ∃ q : Point ι, ChartOne A q (expo K α * expo K β) p ε₀ ∧ α * n ≤ A.rank q.B ∧
      q.s 0 = powerBudget n (2 + h / 4) ∧ q.H = powerBudget n (2 + h) := by
  set ρ := expo K α * expo K β with hρ_def
  have hρ1 : ρ ≤ 1 := by
    have := mul_le_mul (expo_le_one (K := K) hα) (expo_le_one (K := K) hβ) (expo_pos K β).le
      zero_le_one
    rwa [one_mul] at this
  have hh1 : h ≤ 1 := hhρ.trans hρ1
  have hs0 : 0 < h ^ 2 := by positivity
  have hs1 : h ^ 2 ≤ 1 := by nlinarith
  have hsh : h ^ 2 ≤ h := by nlinarith
  have hK2 : 2 ≤ K + 96 := by omega
  have hsq : ((K + 96 : ℕ) : ℝ) ^ 2 ≥ 2 * ((48 : ℕ) : ℝ) ^ 2 := by
    have h96 : (96 : ℝ) ≤ ((K + 96 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) K]
    have := pow_le_pow_left₀ (by norm_num) h96 2
    push_cast at this ⊢; linarith
  have hbig48 : (48 : ℝ) ≤ ((48 : ℕ) : ℝ) / h ^ 2 := by
    push_cast; rw [le_div_iff₀ hs0]; linarith
  have up : ∀ (β' L : ℝ), h ^ 2 / ((48 : ℕ) : ℝ) ≤ β' → 1 ≤ L → L ≤ 2304 →
      L ≤ (n:ℝ) ^ β' := by
    intro β' L hβ' h1 h2
    refine pow_ge_of_big (K := K + 96) (a := 48) (c := 2) hK2 (by norm_num)
      (by push_cast at hsq ⊢; linarith)
      hs0 hs1 hβ' h1 ?_ hn
    have : (48 : ℝ) ^ 2 ≤ (((48 : ℕ) : ℝ) / h ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hbig48 2
    linarith
  have uplog : ∀ (β' M : ℝ), h ^ 2 / ((48 : ℕ) : ℝ) ≤ β' → 0 ≤ M → M ≤ 48 →
      M * Real.log n ≤ (n:ℝ) ^ β' := by
    intro β' M hβ' h0 h1
    exact log_le_of_big (K := K + 96) (a := 48) (c := 1) (by omega) (by norm_num) (by omega)
      hs0 hs1 hβ' h0 (by rw [pow_one]; linarith) hn
  have hgA := geomA_ge hh hh1
  have hβA : h ^ 2 / ((48 : ℕ) : ℝ) ≤ geomA h / 2 := by push_cast; linarith
  have hβh : h ^ 2 / ((48 : ℕ) : ℝ) ≤ h / 4 := by push_cast; linarith
  have hβh8 : h ^ 2 / ((48 : ℕ) : ℝ) ≤ h / 4 / 2 := by push_cast; linarith
  have hβρ : h ^ 2 / ((48 : ℕ) : ℝ) ≤ ρ := by push_cast; linarith
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2); norm_num at this ⊢; linarith
  have hlog2 : ∀ (β' : ℝ), h ^ 2 / ((48 : ℕ) : ℝ) ≤ β' →
      2 * (Real.log n / Real.log 2) ≤ (n:ℝ) ^ β' := by
    intro β' hβ'
    have h1 := uplog β' 4 hβ' (by norm_num) (by norm_num)
    have hl0 : 0 ≤ Real.log n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      · exact Real.log_nonneg (by exact_mod_cast h0)
    have : 2 * (Real.log n / Real.log 2) ≤ 4 * Real.log n := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have h400 := up (h / 4) 400 hβh (by norm_num) (by norm_num)
  have hn5 : 5 ≤ n := by
    have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_exp (by positivity)) hn
    have : (n:ℝ) ^ (h / 4) ≤ n := by
      calc (n:ℝ) ^ (h / 4) ≤ (n:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = n := Real.rpow_one _
    have : (5 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hbigK : big K ρ ≤ n :=
    (big_le_big hK1 (by omega) hs0 (hsh.trans hhρ) hρ1).trans hn
  exact chart_one hK hα hα1 hβ hβ1 hbigK A hc hs hcong hh hhρ hhε hhp hfloor hcoarse hn5
    (up _ 2 hβA (by norm_num) (by norm_num)) h400 (hlog2 _ hβA)
    (up ρ 20 hβρ (by norm_num) (by norm_num))
    (route_short_at (b := h / 4) (by positivity) (by omega)
      (up _ 13 hβh8 (by norm_num) (by norm_num)) (hlog2 _ hβh8))

end Cerny.Effective.C2
