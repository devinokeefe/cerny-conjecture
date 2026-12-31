module

public import Cerny.Main
public import Cerny.Effective.C1.Ratio
public import Cerny.Effective.C1.Windows
public import Cerny.Effective.C1.Terminal

/-!
# Plateau windows from the Case B drop

At one size: the two windows of `windows_gen`, the integer ratio `k ≥ 2` between their levels
(the integer ratio of two flat lengths and the drop `ζ/128`), and the terminal word of
`terminal_word`. All data of the `Windows` structure, with explicit size conditions.
-/

@[expose] public section

namespace Cerny.Effective.C1

open Cerny

universe u

variable {ι : Type u} {n : ℕ}

/-- `4 r(n^p) + J n^2 ≤ n^{p'}` when `p ≥ 2`, `p' - p ≥ β` and `4 + J ≤ n^β`. -/
theorem budget_room {p p' β : ℝ} {J : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) (hpp : β ≤ p' - p)
    (hJ : (4 + J : ℝ) ≤ (n : ℝ) ^ β) :
    4 * powerBudget n p + J * n ^ 2 ≤ powerBudget n p' := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  apply Nat.le_floor
  push_cast
  have hs : (powerBudget n p : ℝ) ≤ (n : ℝ) ^ p := powerBudget_le p
  have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ p := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by exact_mod_cast hp)
  have he : (n : ℝ) ^ β * (n : ℝ) ^ p ≤ (n : ℝ) ^ p' := by
    rw [← Real.rpow_add hn0]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hpn : 0 ≤ (n : ℝ) ^ p := by positivity
  have : (4 + J : ℝ) * (n : ℝ) ^ p ≤ (n : ℝ) ^ β * (n : ℝ) ^ p :=
    mul_le_mul_of_nonneg_right hJ hpn
  nlinarith

/-- The integer ratio between the two windows (Theorem 3.5 (d) before the drop). -/
theorem ratio_windows (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hn : 2 ≤ n)
    {ζ η β p₀ p₁ q₀ q₁ : ℝ} (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) (hη : 0 < η) (hβ0 : 0 ≤ β)
    (hp₀ : 2 ≤ p₀)
    (hpq : p₁ ≤ q₀) (hβp : β ≤ p₁ - p₀) (hβq : β ≤ q₁ - q₀)
    (hJ : (4 + ⌈4 / η⌉₊ : ℝ) ≤ (n : ℝ) ^ β)
    (hfp : A.rankR (powerBudget n p₀) - A.rankR (powerBudget n p₁) ≤ η * n)
    (hfq : A.rankR (powerBudget n q₀) - A.rankR (powerBudget n q₁) ≤ η * n)
    (hz : ζ * n ≤ A.rankR (powerBudget n q₁)) :
    ∃ k : ℕ, 1 ≤ k ∧
      |A.rankR (powerBudget n p₀) / A.rankR (powerBudget n q₀) - k| ≤ 136 * η / ζ ^ 3 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set J := ⌈4 / η⌉₊ with hJdef
  have hJ2 : 4 / η ≤ (2 : ℝ) ^ J := by
    have h1 : 4 / η ≤ J := Nat.le_ceil _
    have h2 : (J : ℝ) ≤ 2 ^ J := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  have hs := budget_room (J := J) (show 1 ≤ n by omega) hp₀ hβp hJ
  have ht := budget_room (J := J) (show 1 ≤ n by omega) (by linarith) hβq hJ
  have hst : powerBudget n p₀ ≤ powerBudget n q₀ := powerBudget_mono hn1 (by linarith)
  have hz' : 2 * (ζ / 2) * n ≤ A.rankR (4 * powerBudget n q₀ + J * n ^ 2) := by
    have := A.rankR_antitone ht
    linarith
  have hfs : A.rankR (powerBudget n p₀) - A.rankR (4 * powerBudget n p₀ + J * n ^ 2) ≤ η * n := by
    have := A.rankR_antitone hs
    linarith
  have hft : A.rankR (powerBudget n q₀) - A.rankR (4 * powerBudget n q₀ + J * n ^ 2) ≤ η * n := by
    have := A.rankR_antitone ht
    linarith
  obtain ⟨k, hk, hb⟩ := ratio_of_flat (ζ / 2) η (by positivity) (by linarith) hη hn A hc J
    (powerBudget n p₀) (powerBudget n q₀) hJ2 hst hz' hfs hft
  refine ⟨k, hk, hb.trans (le_of_eq ?_)⟩
  field_simp
  ring

/-- A density bound gives a rank bound. -/
theorem diff_le_of_abs {a b η N : ℝ} (hN : 0 < N) (h : |a / N - b / N| ≤ η) : b - a ≤ η * N := by
  have h1 := (abs_le.mp h).1
  have h2 : (b - a) / N ≤ η := by rw [sub_div]; linarith
  rwa [div_le_iff₀ hN] at h2

/-- The size conditions of `drop_data` from one power bound. -/
theorem drop_sizes {tol ζ N : ℝ} (htol : 0 < tol) (htolζ : tol ≤ ζ) (hζ1 : ζ ≤ 1)
    (hN : 70000 / tol ^ 4 ≤ N) :
    2 / (tol * ζ ^ 3 / 17408) ≤ N ∧ (4 + ⌈4 / (tol * ζ ^ 3 / 17408)⌉₊ : ℝ) ≤ N ∧
      2 / ζ ≤ N ∧ 18 / tol ^ 3 ≤ N := by
  have htol1 : tol ≤ 1 := htolζ.trans hζ1
  have hζ0 : 0 < ζ := lt_of_lt_of_le htol htolζ
  have h4 : tol ^ 4 ≤ tol * ζ ^ 3 := by
    have : tol ^ 3 ≤ ζ ^ 3 := pow_le_pow_left₀ htol.le htolζ 3
    nlinarith
  have ht4 : 0 < tol ^ 4 := by positivity
  have ht41 : tol ^ 4 ≤ 1 := pow_le_one₀ htol.le htol1
  set u := 1 / tol ^ 4 with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ ht4]; linarith
  have hN' : 70000 * u ≤ N := by rw [hu]; rwa [mul_one_div]
  have hinv : 1 / (tol * ζ ^ 3 / 17408) ≤ 17408 * u := by
    rw [hu, one_div_div, div_le_iff₀ (by positivity)]
    rw [show 17408 * (1 / tol ^ 4) * (tol * ζ ^ 3) = 17408 * ((tol * ζ ^ 3) / tol ^ 4) by ring]
    have : 1 ≤ (tol * ζ ^ 3) / tol ^ 4 := by rw [le_div_iff₀ ht4]; linarith
    linarith
  have hv : 4 / (tol * ζ ^ 3 / 17408) ≤ 69632 * u := by
    rw [div_eq_mul_one_div 4]; linarith
  have h43 : tol ^ 4 ≤ tol ^ 3 := pow_le_pow_of_le_one htol.le htol1 (by norm_num)
  have h41 : tol ^ 4 ≤ tol := pow_le_of_le_one htol.le htol1 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_eq_mul_one_div 2]; linarith
  · have h1 : (⌈4 / (tol * ζ ^ 3 / 17408)⌉₊ : ℝ) ≤ 4 / (tol * ζ ^ 3 / 17408) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  · have : 1 / ζ ≤ u := by rw [hu]; exact one_div_le_one_div_of_le ht4 (h41.trans htolζ)
    rw [div_eq_mul_one_div 2]; linarith
  · have : 1 / tol ^ 3 ≤ u := by rw [hu]; exact one_div_le_one_div_of_le ht4 h43
    rw [div_eq_mul_one_div 18]; linarith

/-- The terminal correction `P n^{q₁}/n^3` is at most `tol/2`. -/
theorem terminal_small {P tol ζ q₁ β : ℝ} (htol : 0 < tol) (htolζ : tol ≤ ζ)
    (hP0 : 0 ≤ P) (hP9 : P ≤ 9 / (ζ * tol)) (hn : 1 ≤ n) (hq : q₁ + β ≤ 3)
    (hnb : 18 / tol ^ 3 ≤ (n : ℝ) ^ β) :
    P * (powerBudget n q₁ : ℝ) / (n : ℝ) ^ 3 ≤ tol / 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hζ0 : 0 < ζ := lt_of_lt_of_le htol htolζ
  have hPtol : P * tol ^ 2 ≤ 9 := by
    have h1 : P * (ζ * tol) ≤ 9 := by rwa [le_div_iff₀ (by positivity)] at hP9
    have h2 : P * tol ^ 2 ≤ P * (ζ * tol) := by
      apply mul_le_mul_of_nonneg_left _ hP0
      nlinarith
    linarith
  have hq' : (powerBudget n q₁ : ℝ) * (n : ℝ) ^ β ≤ (n : ℝ) ^ 3 := by
    have h1 : (powerBudget n q₁ : ℝ) ≤ (n : ℝ) ^ q₁ := powerBudget_le q₁
    have h2 : (n : ℝ) ^ q₁ * (n : ℝ) ^ β ≤ (n : ℝ) ^ 3 := by
      rw [← Real.rpow_add hn0]
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 hq
    nlinarith [Real.rpow_nonneg hn0.le β]
  have hb : 18 ≤ tol ^ 3 * (n : ℝ) ^ β := by rwa [div_le_iff₀' (by positivity)] at hnb
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  -- P t · 2 · 18 ≤ P t · 2 · tol^3 n^β ≤ 2 tol^3 P n^3 ≤ 18 tol n^3
  have ht0 : (0 : ℝ) ≤ powerBudget n q₁ := Nat.cast_nonneg _
  have h1 : P * powerBudget n q₁ * 2 * 18 ≤ P * powerBudget n q₁ * 2 * (tol ^ 3 * (n : ℝ) ^ β) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have h2 : P * powerBudget n q₁ * 2 * (tol ^ 3 * (n : ℝ) ^ β) ≤ 2 * tol ^ 3 * P * (n : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_left hq' (by positivity : (0 : ℝ) ≤ 2 * tol ^ 3 * P)
    nlinarith
  have h3 : 2 * tol ^ 3 * P * (n : ℝ) ^ 3 ≤ 18 * (tol * (n : ℝ) ^ 3) := by
    have := mul_le_mul_of_nonneg_left hPtol (by positivity : (0 : ℝ) ≤ 2 * tol * (n : ℝ) ^ 3)
    nlinarith
  nlinarith

/-- The windows part of `drop_data`. -/
theorem drop_windows (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hn : 2 ≤ n) {ζ δ c η : ℝ} {L : ℕ} (hζ : 0 < ζ) (hL : 1 < 2 ^ L * ζ)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hη : 0 < η) (hηζ : η ≤ ζ)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold)
    (hlog : 4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ ((c / 4) ^ (128 * L) * (δ / 2)))
    (h2η : 2 / η ≤ (n : ℝ) ^ ((c / 4) ^ (128 * L) * (δ / 2))) :
    ∃ p₀ p₁ q₀ q₁ : ℝ, 2 < p₀ ∧ p₀ < p₁ ∧ p₁ ≤ 2 + δ ∧ p₀ - 2 ≤ c * (p₁ - p₀) ∧
      (c / 4) ^ (128 * L) * (δ / 2) ≤ p₁ - p₀ ∧
      (∀ h, p₀ ≤ h → h ≤ p₁ →
        |A.rankR (powerBudget n h) / n - A.rankR (powerBudget n p₀) / n| ≤ η) ∧
      3 - δ / 2 ≤ q₀ ∧ q₀ < q₁ ∧ q₁ < 3 ∧ 3 - q₁ ≤ c * (q₁ - q₀) ∧
      (c / 4) ^ (128 * L) * (δ / 2) ≤ q₁ - q₀ ∧ 2 * ((c / 4) ^ (128 * L) * (δ / 2)) ≤ 3 - q₁ ∧
      (∀ h, q₀ ≤ h → h ≤ q₁ →
        |A.rankR (powerBudget n h) / n - A.rankR (powerBudget n q₀) / n| ≤ η) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set β := (c / 4) ^ (128 * L) * (δ / 2) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : (c / 4) ^ (128 * L) * δ = 2 * β := by rw [hβ]; ring
  have hmono : (n : ℝ) ^ β ≤ (n : ℝ) ^ ((c / 4) ^ (128 * L) * δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by rw [hβ1]; linarith)
  obtain ⟨⟨p₀, p₁, hp0, hp01, hp1, hpstart, hpw, hpflat⟩, -⟩ :=
    windows_gen ζ η c δ L hζ hL hη hηζ hc0 hc1 hδ hδ4 n hn (hlog.trans hmono) (h2η.trans hmono)
      A hc hs ht
  obtain ⟨-, ⟨q₀, q₁, hq0, hq01, hq1, hqfin, hqw, hq3, hqflat⟩⟩ :=
    windows_gen ζ η c (δ / 2) L hζ hL hη hηζ hc0 hc1 (by positivity) (by linarith) n hn hlog
      h2η A hc hs ht
  rw [hβ1] at hpw
  exact ⟨p₀, p₁, q₀, q₁, hp0, hp01, hp1, hpstart, by linarith, hpflat, hq0, hq01, hq1, hqfin,
    hqw, hq3, hqflat⟩

/-- The levels part of `drop_data`: `k ≥ 2` and `|x - k z| ≤ tol / 128`. -/
theorem drop_levels {x z ζ tol r : ℝ} {k : ℕ} (hz0 : 0 < z) (hz1 : z ≤ 1) (htolζ : tol ≤ ζ)
    (hr : r = x / z) (hkb : |r - k| ≤ tol / 128) (hk1 : 1 ≤ k) (hdrop : ζ / 128 < x - z) :
    2 ≤ k ∧ |x - k * z| ≤ tol / 128 := by
  subst hr
  have hxk : |x - k * z| ≤ tol / 128 := by
    have e : x - k * z = z * (x / z - k) := by field_simp
    rw [e, abs_mul, abs_of_pos hz0]
    calc z * |x / z - k| ≤ 1 * (tol / 128) :=
          mul_le_mul hz1 hkb (abs_nonneg _) zero_le_one
      _ = tol / 128 := one_mul _
  refine ⟨?_, hxk⟩
  by_contra hk
  have hk1' : k = 1 := by omega
  rw [hk1'] at hxk
  simp only [Nat.cast_one, one_mul] at hxk
  have := (abs_le.mp hxk).2
  linarith

/-- All data of `Windows`, from the drop, with explicit size conditions. -/
theorem drop_data (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hn : 2 ≤ n) {ζ δ c tol : ℝ} {L : ℕ} (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) (hL : 1 < 2 ^ L * ζ)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (htol : 0 < tol)
    (htolζ : tol ≤ ζ) (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold)
    (hdrop : ζ / 128 < A.rankR (powerBudget n (2 + δ)) / n -
      A.rankR (powerBudget n (3 - δ / 2)) / n)
    (hlog : 4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ ((c / 4) ^ (128 * L) * (δ / 2)))
    (hbig : 70000 / tol ^ 4 ≤ (n : ℝ) ^ ((c / 4) ^ (128 * L) * (δ / 2))) :
    ∃ (p₀ p₁ q₀ q₁ x z : ℝ) (k : ℕ) (P : ℝ) (w : List ι),
      2 < p₀ ∧ p₀ < p₁ ∧ p₁ < q₀ ∧ q₀ < q₁ ∧ q₁ < 3 ∧
      p₀ - 2 ≤ c * (p₁ - p₀) ∧ 3 - q₁ ≤ c * (q₁ - q₀) ∧
      (∀ h, p₀ ≤ h → h ≤ p₁ → |A.rankR (powerBudget n h) / n - x| ≤ tol) ∧
      (∀ h, q₀ ≤ h → h ≤ q₁ → |A.rankR (powerBudget n h) / n - z| ≤ tol) ∧
      2 ≤ k ∧ |x - k * z| ≤ tol ∧
      1 ≤ P ∧ P ≤ 9 / (ζ * tol) ∧ A.PriceMinimizer (P / (n : ℝ) ^ 2) w ∧
      (w.length : ℝ) ≤ tol * (n : ℝ) ^ 3 ∧ (A.rank w : ℝ) / n ≤ z + tol ∧
      p₁ ≤ 2 + δ ∧ 3 - δ / 2 ≤ q₀ ∧
      (c / 4) ^ (128 * L) * (δ / 2) ≤ p₁ - p₀ ∧ (c / 4) ^ (128 * L) * (δ / 2) ≤ q₁ - q₀ ∧
      ζ ≤ (A.rank w : ℝ) / n := by
  set β := (c / 4) ^ (128 * L) * (δ / 2) with hβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hζ1 : ζ ≤ 1 := by linarith
  have hβ0 : 0 < β := by positivity
  obtain ⟨h2η, hJ, h2ζ, hP18⟩ := drop_sizes htol htolζ hζ1 hbig
  set η := tol * ζ ^ 3 / 17408 with hη
  have hη0 : 0 < η := by positivity
  have hζ3 : ζ ^ 3 ≤ 1 := pow_le_one₀ hζ.le hζ1
  have hηhalf : η ≤ tol / 2 := by
    rw [hη, div_le_iff₀ (by norm_num)]; nlinarith
  have hηtol : η ≤ tol := by linarith
  obtain ⟨p₀, p₁, q₀, q₁, hp0, hp01, hp1, hpstart, hpw, hpflat, hq0, hq01, hq1, hqfin, hqw,
    hq3, hqflat⟩ :=
    drop_windows A hc hs hn hζ hL hδ hδ4 hc0 hc1 hη0 (hηtol.trans htolζ) ht hlog h2η
  set x := A.rankR (powerBudget n p₀) / n with hx
  set z := A.rankR (powerBudget n q₀) / n with hz
  have hfp := diff_le_of_abs hn0 (hpflat p₁ hp01.le le_rfl)
  have hfq := diff_le_of_abs hn0 (hqflat q₁ hq01.le le_rfl)
  have hzq : ζ * n ≤ A.rankR (powerBudget n q₁) :=
    rank_floor_pow A hs ht (budget_of_pow hζ (by omega) (by linarith) h2ζ)
  obtain ⟨k, hk1, hkb⟩ := ratio_windows A hc hn hζ hζ4 hη0 hβ0.le hp0.le (by linarith)
    (by linarith) hqw hJ hfp hfq hzq
  have hk136 : 136 * η / ζ ^ 3 = tol / 128 := by rw [hη]; field_simp; ring
  rw [hk136] at hkb
  have hz0 : 0 < z := div_pos (A.rankR_pos _) hn0
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one hn0]; simpa using A.rankR_le_card (powerBudget n q₀)
  have hratio : A.rankR (powerBudget n p₀) / A.rankR (powerBudget n q₀) = x / z := by
    rw [hx, hz]; field_simp
  have hxd : A.rankR (powerBudget n (2 + δ)) / n ≤ x :=
    div_le_div_of_nonneg_right (A.rankR_antitone (powerBudget_mono hn1 (by linarith))) hn0.le
  have hzd : z ≤ A.rankR (powerBudget n (3 - δ / 2)) / n :=
    div_le_div_of_nonneg_right (A.rankR_antitone (powerBudget_mono hn1 (by linarith))) hn0.le
  obtain ⟨hk2, hxk⟩ := drop_levels hz0 hz1 htolζ hratio hkb hk1 (by linarith)
  obtain ⟨P, w, hP1, hP9, hw, hwlen, hwr, hwt⟩ :=
    terminal_word A hs hζ hζ1 htol htolζ ht (by omega)
  have hterm : (A.rank w : ℝ) / n ≤ z + tol := by
    have h1 := hwt (powerBudget n q₁)
    have h2 : A.rankR (powerBudget n q₁) / n ≤ z + η := by
      have := hqflat q₁ hq01.le le_rfl
      rw [abs_le] at this
      linarith [this.2]
    have h3 := terminal_small htol htolζ (by linarith) hP9 (show 1 ≤ n by omega)
      (show q₁ + β ≤ 3 by linarith) hP18
    linarith
  refine ⟨p₀, p₁, q₀, q₁, x, z, k, P, w, hp0, hp01, by linarith, hq01, hq1, hpstart, hqfin,
    fun h hh hh' => (hpflat h hh hh').trans hηtol, fun h hh hh' => (hqflat h hh hh').trans hηtol,
    hk2, by linarith, hP1, hP9, hw, hwlen, hterm, hp1, hq0, hpw, hqw, hwr⟩

end Cerny.Effective.C1
