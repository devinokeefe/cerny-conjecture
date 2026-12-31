module

public import Cerny.Effective.C1.Drop

/-!
# The plateau lemmas above one threshold

The size conditions of `windows_gen`, `drop_data` and `terminal_word`, derived from a single
threshold `big K σ ≤ n` with `K` absolute.
-/

@[expose] public section

namespace Cerny.Effective.C1

open Cerny

universe u

/-- `levels ζ` windows suffice: `2^{log₂ ⌊1/ζ⌋ + 1} ζ > 1`. -/
theorem two_pow_levels {ζ : ℝ} (hζ : 0 < ζ) : 1 < 2 ^ (Nat.log 2 ⌊1 / ζ⌋₊ + 1) * ζ := by
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊1 / ζ⌋₊
  have h2 : (⌊1 / ζ⌋₊ : ℝ) + 1 ≤ 2 ^ (Nat.log 2 ⌊1 / ζ⌋₊ + 1) := by exact_mod_cast h1
  have h3 := Nat.lt_floor_add_one (1 / ζ)
  have h4 : 1 / ζ < 2 ^ (Nat.log 2 ⌊1 / ζ⌋₊ + 1) := by linarith
  rwa [div_lt_iff₀ hζ] at h4

/-- A tolerance below `(ζ/K)^K` is below `ζ`. -/
theorem le_of_gauge {ζ tol : ℝ} {K : ℕ} (hK : 1 ≤ K) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (htol : tol ≤ (ζ / K) ^ K) : tol ≤ ζ := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : ζ / K ≤ ζ := div_le_self hζ.le hK1
  have h2 : (ζ / K) ^ K ≤ ζ / K := pow_le_of_le_one (by positivity)
    ((div_le_self hζ.le hK1).trans hζ1) (by omega)
  linarith

variable {ι : Type u} {n : ℕ}

/-- `drop_data` above `big 217840000 (tol δ c^L)`, with widths at least `(δ c^L/K)^K` for every
`K ≥ 384`. -/
theorem drop_big (ζ δ c tol : ℝ) (L : ℕ) (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) (hL : 1 < 2 ^ L * ζ)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (htol : 0 < tol)
    (htolζ : tol ≤ ζ) (n : ℕ) (hn : big 217840000 (tol * δ * c ^ L) ≤ n)
    (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold)
    (hdrop : ζ / 128 < A.rankR (powerBudget n (2 + δ)) / n -
      A.rankR (powerBudget n (3 - δ / 2)) / n) :
    2 ≤ n ∧ ∃ (p₀ p₁ q₀ q₁ x z : ℝ) (k : ℕ) (P : ℝ) (w : List ι),
      2 < p₀ ∧ p₀ < p₁ ∧ p₁ < q₀ ∧ q₀ < q₁ ∧ q₁ < 3 ∧
      p₀ - 2 ≤ c * (p₁ - p₀) ∧ 3 - q₁ ≤ c * (q₁ - q₀) ∧
      (∀ h, p₀ ≤ h → h ≤ p₁ → |A.rankR (powerBudget n h) / n - x| ≤ tol) ∧
      (∀ h, q₀ ≤ h → h ≤ q₁ → |A.rankR (powerBudget n h) / n - z| ≤ tol) ∧
      2 ≤ k ∧ |x - k * z| ≤ tol ∧
      1 ≤ P ∧ P ≤ 9 / (ζ * tol) ∧ A.PriceMinimizer (P / (n : ℝ) ^ 2) w ∧
      (w.length : ℝ) ≤ tol * (n : ℝ) ^ 3 ∧ (A.rank w : ℝ) / n ≤ z + tol ∧
      p₁ ≤ 2 + δ ∧ 3 - δ / 2 ≤ q₀ ∧
      (∀ K : ℕ, 384 ≤ K → (δ * c ^ L / K) ^ K ≤ p₁ - p₀ ∧ (δ * c ^ L / K) ^ K ≤ q₁ - q₀) ∧
      ζ ≤ (A.rank w : ℝ) / n := by
  set σ := tol * δ * c ^ L with hσ
  set β := (c / 4) ^ (128 * L) * (δ / 2) with hβ
  have hζ1 : ζ ≤ 1 := by linarith
  have htol1 : tol ≤ 1 := htolζ.trans hζ1
  have hcL : c ^ L ≤ 1 := pow_le_one₀ hc0.le (by linarith)
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := by
    have h : tol * δ ≤ 1 := by nlinarith
    rw [hσ]
    calc tol * δ * c ^ L ≤ 1 * 1 := mul_le_mul h hcL (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hσtol : σ ≤ tol := by
    have h : δ * c ^ L ≤ 1 := by nlinarith
    rw [hσ, mul_assoc]
    calc tol * (δ * c ^ L) ≤ tol * 1 := mul_le_mul_of_nonneg_left h htol.le
      _ = tol := mul_one _
  have hβσ : σ ^ 385 / 2 ≤ β := by
    have := beta_ge (L := L) htol htol1 hc0 hc1 hδ (by linarith)
    rw [show tol * c ^ L * δ = σ by rw [hσ]; ring] at this
    rw [hβ]; linarith
  have hβ1 : β ≤ 1 := by
    have : (c / 4) ^ (128 * L) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    nlinarith
  have hβ0 : 0 < β := by positivity
  have hb : ∀ x : ℝ, σ ^ 389 / ((140000 : ℕ) : ℝ) ≤ x → big 2 x ≤ n := fun x hx =>
    (big_two_le (m := 389) (C := 140000) (by norm_num) (by norm_num) hσ0 hσ1 hx).trans hn
  have hσ389 : σ ^ 389 ≤ σ ^ 385 := pow_le_pow_of_le_one hσ0.le hσ1 (by norm_num)
  have h1 : big 2 (β / 16) ≤ n := hb _ (by push_cast; linarith)
  have hn3 := three_le_of_big (by positivity) (by linarith) h1
  have hlog := clog_le_rpow hβ0 hβ1 h1
  have h2 : big 2 (β / (70000 / tol ^ 4)) ≤ n := by
    apply hb
    rw [div_div_eq_mul_div]
    push_cast
    have h4 : σ ^ 4 ≤ tol ^ 4 := pow_le_pow_left₀ hσ0.le hσtol 4
    have : σ ^ 389 / 2 ≤ β * tol ^ 4 := by
      rw [show 389 = 385 + 4 by rfl, pow_add]
      have := mul_le_mul hβσ h4 (by positivity) hβ0.le
      linarith [show σ ^ 385 * σ ^ 4 / 2 = σ ^ 385 / 2 * σ ^ 4 by ring]
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have hbig := le_rpow_of_big (K := 2) le_rfl hβ0 hβ1
    (show (1 : ℝ) ≤ 70000 / tol ^ 4 by
      rw [le_div_iff₀ (by positivity)]
      have : tol ^ 4 ≤ 1 := pow_le_one₀ htol.le htol1
      linarith) h2
  obtain ⟨p₀, p₁, q₀, q₁, x, z, k, P, w, hp0, hp01, hpq, hq01, hq1, hpst, hqfin, hpf, hqf, hk2,
    hxk, hP1, hP9, hw, hwlen, hterm, hp1, hq0, hpw, hqw, hwr⟩ :=
    drop_data A hc hs (by omega) hζ hζ4 hL hδ hδ4 hc0 hc1 htol htolζ ht hdrop hlog hbig
  refine ⟨by omega, p₀, p₁, q₀, q₁, x, z, k, P, w, hp0, hp01, hpq, hq01, hq1, hpst, hqfin, hpf,
    hqf, hk2, hxk, hP1, hP9, hw, hwlen, hterm, hp1, hq0, fun K hK => ?_, hwr⟩
  have hg := width_gauge (L := L) hK hc0 hc1 hδ (by linarith)
  rw [show c ^ L * δ = δ * c ^ L by ring] at hg
  have : (c / 4) ^ (128 * L) * δ / 2 = β := by rw [hβ]; ring
  rw [this] at hg
  exact ⟨hg.trans hpw, hg.trans hqw⟩

end Cerny.Effective.C1
