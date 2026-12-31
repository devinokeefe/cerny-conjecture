module

public import Cerny.Main
public import Cerny.Effective.C1.Window
public import Cerny.Effective.C1.Size

/-!
# The first and the last window

The two windows with window ratio `c/4` and `128 L` candidate windows, where
`2^L ζ > 1`: a coarse window near exponent `2` and one near exponent `3`, each fine on an
interval whose start offset is at most `c` times its width. The width is at least
`β = (c/4)^{128 L} w₀`.
-/

@[expose] public section

namespace Cerny.Effective.C1

open Cerny

universe u

variable {ι : Type u} {n : ℕ}

/-- Linear rank up to `ζ n^3 / 2` at the budget `n^e`. -/
theorem rank_floor_pow (A : DFA ι (Fin n)) (hs : A.Synchronizing) {ζ e : ℝ}
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold)
    (he : 2 * (n : ℝ) ^ e ≤ ζ * (n : ℝ) ^ 3) :
    ζ * n ≤ A.rankR (powerBudget n e) := by
  apply A.rankR_ge_of_budget hs ht
  have := powerBudget_le (n := n) e
  linarith

/-- `2 n^{3 - β} ≤ ζ n^3` once `n^β ≥ 2/ζ`. -/
theorem budget_of_pow {ζ β e : ℝ} (hζ : 0 < ζ) (hn : 1 ≤ n) (he : e ≤ 3 - β)
    (hβ : 2 / ζ ≤ (n : ℝ) ^ β) : 2 * (n : ℝ) ^ e ≤ ζ * (n : ℝ) ^ 3 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (n : ℝ) ^ e ≤ (n : ℝ) ^ (3 - β) := Real.rpow_le_rpow_of_exponent_le hn1 he
  have h2 : (n : ℝ) ^ (3 - β) * (n : ℝ) ^ β = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_add hn0]; norm_num
  have h3 : 2 ≤ ζ * (n : ℝ) ^ β := by rwa [div_le_iff₀' hζ] at hβ
  have h4 : 0 ≤ (n : ℝ) ^ (3 - β) := by positivity
  nlinarith

/-- The first window (Theorem 3.5 (a), (c)). -/
theorem first_window (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hn : 2 ≤ n) {ζ c w₀ : ℝ} {L : ℕ} (hζ : 0 < ζ) (hL : 1 < 2 ^ L * ζ)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hw : 0 < w₀)
    (hw1 : w₀ ≤ 1 / 4) (hlog : 4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ ((c / 4) ^ (128 * L) * w₀))
    (hfl : 2 / ζ ≤ (n : ℝ) ^ ((c / 4) ^ (128 * L) * w₀)) :
    ∃ a : ℝ, (c / 4) ^ (128 * L) * w₀ ≤ a ∧ a ≤ c / 4 * w₀ ∧
      ∀ h h' : ℝ, 2 + 2 * a ≤ h → h ≤ h' → h' ≤ 2 + 4 * a / c - a →
        A.rankR (powerBudget n h) - A.rankR (powerBudget n h') ≤ 1 + (n : ℝ) ^ (1 - a) / 6 := by
  set M := 128 * L with hM
  set r := c / 4 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  set u : ℕ → ℕ := fun j => powerBudget n (2 + r ^ (M - j) * w₀) with hu
  have hβw : r ^ M * w₀ ≤ w₀ := by
    have : r ^ M ≤ 1 := pow_le_one₀ hr0.le hr1
    nlinarith
  have hlast : ζ * n ≤ A.rankR (u M) := by
    apply rank_floor_pow A hs ht
    apply budget_of_pow hζ (by omega) _ hfl
    simp only [Nat.sub_self, pow_zero, one_mul]
    have : r ^ M * w₀ ≤ 1 / 4 := hβw.trans hw1
    linarith
  obtain ⟨j, hj, hco⟩ := pigeon A hL u hlast
  set a := r ^ (M - j) * w₀ with ha
  have hj1 : M - j = (M - (j + 1)) + 1 := by omega
  have hnext : r ^ (M - (j + 1)) * w₀ = 4 * a / c := by
    rw [ha, hj1, pow_succ, hr]; field_simp
  have haβ : r ^ M * w₀ ≤ a := by
    apply mul_le_mul_of_nonneg_right _ hw.le
    exact pow_le_pow_of_le_one hr0.le hr1 (by omega)
  have hac : a ≤ c / 4 * w₀ := by
    rw [ha, hj1, pow_succ]
    have : r ^ (M - (j + 1)) ≤ 1 := pow_le_one₀ hr0.le hr1
    have : r ^ (M - (j + 1)) * r ≤ r := by nlinarith
    rw [← hr]; nlinarith
  refine ⟨a, haβ, hac, fun h h' hh hhh hh' => ?_⟩
  have hco' : 128 * (A.rankR (powerBudget n (2 + a)) - A.rankR (powerBudget n (2 + 4 * a / c))) ≤
      A.rankR (powerBudget n (2 + 4 * a / c)) := by
    have := hco
    simp only [hu] at this
    rw [hnext] at this
    exact this
  have hγ : 4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ a :=
    hlog.trans (Real.rpow_le_rpow_of_exponent_le hn1 haβ)
  have ha0 : 0 ≤ a := by positivity
  exact fine_window A hc hn (e₁ := 2 + a) (e₂ := 2 + 4 * a / c) (γ := a) (κ := a)
    (by linarith) ha0 hco' hγ (by linarith) hhh (by linarith)

/-- The last window (Theorem 3.5 (b), (c)). -/
theorem last_window (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hn : 2 ≤ n) {ζ c w₀ : ℝ} {L : ℕ} (hζ : 0 < ζ) (hL : 1 < 2 ^ L * ζ)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hw : 0 < w₀)
    (hw1 : w₀ ≤ 1 / 4) (hlog : 4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ ((c / 4) ^ (128 * L) * w₀))
    (hfl : 2 / ζ ≤ (n : ℝ) ^ ((c / 4) ^ (128 * L) * w₀)) :
    ∃ b : ℝ, 4 * ((c / 4) ^ (128 * L) * w₀) / c ≤ b ∧ b ≤ w₀ ∧
      ∀ h h' : ℝ, 3 - 3 * b / 4 ≤ h → h ≤ h' → h' ≤ 3 - c * b / 2 →
        A.rankR (powerBudget n h) - A.rankR (powerBudget n h') ≤
          1 + (n : ℝ) ^ (1 - c * b / 4) / 6 := by
  set M := 128 * L with hM
  set r := c / 4 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hM1 : 1 ≤ M := by
    have : 1 ≤ L := by
      by_contra h0
      have : L = 0 := by omega
      subst this
      simp at hL
      have : ζ ≤ 1 := by
        by_contra h1
        push Not at h1
        -- ζ > 1 contradicts the floor: ζ n ≤ rank ≤ n
        have hfloor := rank_floor_pow A hs ht (e := 0) (by
          apply budget_of_pow hζ (by omega) _ hfl
          have : 0 ≤ r ^ M * w₀ := by positivity
          have : r ^ M * w₀ ≤ 1 := by
            have : r ^ M ≤ 1 := pow_le_one₀ hr0.le hr1
            nlinarith
          linarith)
        have hle : A.rankR (powerBudget n 0) ≤ n := by simpa using A.rankR_le_card _
        have hn0 : (0 : ℝ) < n := by linarith
        nlinarith
      linarith
    omega
  set u : ℕ → ℕ := fun j => powerBudget n (3 - r ^ j * w₀) with hu
  have hlast : ζ * n ≤ A.rankR (u M) :=
    rank_floor_pow A hs ht (budget_of_pow hζ (by omega) le_rfl hfl)
  obtain ⟨j, hj, hco⟩ := pigeon A hL u hlast
  set b := r ^ j * w₀ with hb
  have hnext : r ^ (j + 1) * w₀ = c * b / 4 := by
    rw [hb, pow_succ, hr]; ring
  have hbβ : 4 * (r ^ M * w₀) / c ≤ b := by
    have h1 : r ^ M = r ^ (M - 1) * r := by rw [← pow_succ]; congr 1; omega
    have h2 : r ^ (M - 1) ≤ r ^ j := pow_le_pow_of_le_one hr0.le hr1 (by omega)
    rw [h1, hb, hr]
    rw [div_le_iff₀ hc0]
    have : 0 ≤ (c / 4) ^ j * w₀ := by positivity
    have h3 : (c / 4) ^ (M - 1) * w₀ ≤ (c / 4) ^ j * w₀ := mul_le_mul_of_nonneg_right h2 hw.le
    nlinarith
  have hbw : b ≤ w₀ := by
    have : r ^ j ≤ 1 := pow_le_one₀ hr0.le hr1
    rw [hb]; nlinarith
  refine ⟨b, hbβ, hbw, fun h h' hh hhh hh' => ?_⟩
  have hco' : 128 * (A.rankR (powerBudget n (3 - b)) -
      A.rankR (powerBudget n (3 - c * b / 4))) ≤ A.rankR (powerBudget n (3 - c * b / 4)) := by
    have := hco
    simp only [hu] at this
    rw [hnext] at this
    exact this
  have hβ0 : 0 < r ^ M * w₀ := by positivity
  have hβb : r ^ M * w₀ ≤ b / 4 := by
    have : 4 * (r ^ M * w₀) ≤ 4 * (r ^ M * w₀) / c := by
      rw [le_div_iff₀ hc0]; nlinarith
    linarith
  have hγ : 4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ (b / 4) :=
    hlog.trans (Real.rpow_le_rpow_of_exponent_le hn1 hβb)
  have hb0 : 0 ≤ b := by positivity
  exact fine_window A hc hn (e₁ := 3 - b) (e₂ := 3 - c * b / 4) (γ := b / 4) (κ := c * b / 4)
    (by linarith) (by positivity) hco' hγ (by linarith) hhh (by linarith)

/-- The fine error `1 + n^{1-κ}/6`, in density, is at most `tol` once `n^κ ≥ 2/tol`. -/
theorem tol_of_pow {κ tol : ℝ} (hκ1 : κ ≤ 1) (htol : 0 < tol) (hn : 1 ≤ n)
    (hp : 2 / tol ≤ (n : ℝ) ^ κ) : (1 + (n : ℝ) ^ (1 - κ) / 6) / n ≤ tol := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hκn : (n : ℝ) ^ κ ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 hκ1
  have hk0 : 0 < (n : ℝ) ^ κ := by positivity
  have e : (n : ℝ) ^ (1 - κ) = n / (n : ℝ) ^ κ := by
    rw [Real.rpow_sub hn0, Real.rpow_one]
  rw [e, div_le_iff₀ hn0]
  have h2 : 2 ≤ tol * (n : ℝ) ^ κ := by rwa [div_le_iff₀' htol] at hp
  have h3 : n / (n : ℝ) ^ κ ≤ tol * n / 2 := by
    rw [div_le_iff₀ hk0]; nlinarith
  nlinarith

/-- The width gauge `(c^L w₀/K)^K` is below half of `(c/4)^{128 L} w₀`. -/
theorem width_gauge {c w₀ : ℝ} {K L : ℕ} (hK : 384 ≤ K) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    (hw : 0 < w₀) (hw1 : w₀ ≤ 1) :
    (c ^ L * w₀ / K) ^ K ≤ (c / 4) ^ (128 * L) * w₀ / 2 := by
  have hK1 : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
  have hc3 : c ^ 3 ≤ c / 4 := by
    have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith
    calc c ^ 3 = c * c ^ 2 := by ring
      _ ≤ c * (1 / 4) := mul_le_mul_of_nonneg_left hc2 hc0.le
      _ = c / 4 := by ring
  have h1 : c ^ (384 * L) ≤ (c / 4) ^ (128 * L) := by
    rw [show 384 * L = 3 * (128 * L) by ring, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hc3 _
  have h2 : (c ^ L) ^ K ≤ c ^ (384 * L) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hc0.le (by linarith) (by nlinarith)
  have h3 : w₀ ^ K ≤ w₀ := pow_le_of_le_one hw.le hw1 (by omega)
  rw [div_pow, mul_pow]
  have h4 : (2 : ℝ) ≤ (K : ℝ) ^ K := hK1.trans (le_self_pow₀ (by linarith) (by omega))
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h5 : (c ^ L) ^ K * w₀ ^ K ≤ (c / 4) ^ (128 * L) * w₀ :=
    mul_le_mul (h2.trans h1) h3 (by positivity) (by positivity)
  have : 0 ≤ (c / 4) ^ (128 * L) * w₀ := by positivity
  nlinarith

/-- The scale `β = (c/4)^{128 L} w₀` is at least `σ^{385}` for `σ = tol c^L w₀`. -/
theorem beta_ge {tol c w₀ : ℝ} {L : ℕ} (ht : 0 < tol) (ht1 : tol ≤ 1) (hc0 : 0 < c)
    (hc1 : c ≤ 1 / 2) (hw : 0 < w₀) (hw1 : w₀ ≤ 1) :
    (tol * c ^ L * w₀) ^ 385 ≤ (c / 4) ^ (128 * L) * w₀ := by
  have hcL : 0 < c ^ L := by positivity
  have hcL1 : c ^ L ≤ 1 := pow_le_one₀ hc0.le (by linarith)
  have hσc : tol * c ^ L * w₀ ≤ c ^ L := by
    have : tol * w₀ ≤ 1 := by nlinarith
    nlinarith
  have hσw : tol * c ^ L * w₀ ≤ w₀ := by
    have : tol * c ^ L ≤ 1 := by nlinarith
    nlinarith
  have hσ0 : 0 < tol * c ^ L * w₀ := by positivity
  have hc3 : c ^ 3 ≤ c / 4 := by
    have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith
    calc c ^ 3 = c * c ^ 2 := by ring
      _ ≤ c * (1 / 4) := mul_le_mul_of_nonneg_left hc2 hc0.le
      _ = c / 4 := by ring
  have h1 : (c ^ L) ^ 384 ≤ (c / 4) ^ (128 * L) := by
    rw [← pow_mul, show L * 384 = 3 * (128 * L) by ring, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hc3 _
  rw [show 385 = 384 + 1 by rfl, pow_succ]
  exact mul_le_mul ((pow_le_pow_left₀ hσ0.le hσc 384).trans h1) hσw hσ0.le (by positivity)

/-- The corrected FPL (b)–(e): transition-free windows near both ends of `(2, 3)`, with start
offset at most `c` times the width and width at least `β = (c/4)^{128 L} w₀`. -/
theorem windows_gen (ζ tol c w₀ : ℝ) (L : ℕ) (hζ : 0 < ζ) (hL : 1 < 2 ^ L * ζ)
    (htol : 0 < tol) (htolζ : tol ≤ ζ) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (hw : 0 < w₀)
    (hw1 : w₀ ≤ 1 / 4) (n : ℕ) (hn : 2 ≤ n)
    (hlog : 4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ ((c / 4) ^ (128 * L) * w₀))
    (hfl : 2 / tol ≤ (n : ℝ) ^ ((c / 4) ^ (128 * L) * w₀))
    (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold) :
    (∃ p₀ p₁ : ℝ, 2 < p₀ ∧ p₀ < p₁ ∧ p₁ ≤ 2 + w₀ ∧ p₀ - 2 ≤ c * (p₁ - p₀) ∧
        (c / 4) ^ (128 * L) * w₀ ≤ p₁ - p₀ ∧
        ∀ h, p₀ ≤ h → h ≤ p₁ →
          |A.rankR (powerBudget n h) / n - A.rankR (powerBudget n p₀) / n| ≤ tol) ∧
    (∃ q₀ q₁ : ℝ, 3 - w₀ ≤ q₀ ∧ q₀ < q₁ ∧ q₁ < 3 ∧ 3 - q₁ ≤ c * (q₁ - q₀) ∧
        (c / 4) ^ (128 * L) * w₀ ≤ q₁ - q₀ ∧ 2 * ((c / 4) ^ (128 * L) * w₀) ≤ 3 - q₁ ∧
        ∀ h, q₀ ≤ h → h ≤ q₁ →
          |A.rankR (powerBudget n h) / n - A.rankR (powerBudget n q₀) / n| ≤ tol) := by
  set β := (c / 4) ^ (128 * L) * w₀ with hβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hfl' : 2 / ζ ≤ (n : ℝ) ^ β :=
    (div_le_div_of_nonneg_left (by norm_num) htol htolζ).trans hfl
  have hβ0 : 0 < β := by positivity
  -- a fine bound at density `tol` from the rank bound
  have hdens : ∀ {h₁ h₂ κ : ℝ}, β ≤ κ → κ ≤ 1 → h₁ ≤ h₂ →
      A.rankR (powerBudget n h₁) - A.rankR (powerBudget n h₂) ≤ 1 + (n : ℝ) ^ (1 - κ) / 6 →
      |A.rankR (powerBudget n h₂) / n - A.rankR (powerBudget n h₁) / n| ≤ tol := by
    intro h₁ h₂ κ hβκ hκ1 h12 hb
    have hmono : A.rankR (powerBudget n h₂) ≤ A.rankR (powerBudget n h₁) :=
      A.rankR_antitone (powerBudget_mono hn1 h12)
    have hp : 2 / tol ≤ (n : ℝ) ^ κ := hfl.trans (Real.rpow_le_rpow_of_exponent_le hn1 hβκ)
    have htk := tol_of_pow hκ1 htol (by omega) hp
    rw [abs_sub_comm, abs_of_nonneg (by rw [← sub_div]; exact div_nonneg (by linarith) hn0.le),
      ← sub_div]
    exact (div_le_div_of_nonneg_right hb hn0.le).trans htk
  refine ⟨?_, ?_⟩
  · obtain ⟨a, haβ, hac, hfine⟩ := first_window A hc hs hn hζ hL ht hc0 hc1 hw hw1 hlog hfl'
    have ha0 : 0 < a := lt_of_lt_of_le hβ0 haβ
    have hwide : 5 * a ≤ 4 * a / c - 3 * a := by
      have : 8 * a ≤ 4 * a / c := by rw [le_div_iff₀ hc0]; nlinarith
      linarith
    refine ⟨2 + 2 * a, 2 + 4 * a / c - a, by linarith, by linarith, ?_, ?_, by linarith, ?_⟩
    · have : 4 * a / c ≤ w₀ := by
        rw [div_le_iff₀ hc0]; linarith
      linarith
    · have : c * (4 * a / c) = 4 * a := by field_simp
      nlinarith
    · intro h hh hh'
      have : c / 4 * w₀ ≤ 1 := by nlinarith
      exact hdens (κ := a) haβ (by linarith) hh
        (hfine (2 + 2 * a) h le_rfl hh hh')
  · obtain ⟨b, hbβ, hbw, hfine⟩ := last_window A hc hs hn hζ hL ht hc0 hc1 hw hw1 hlog hfl'
    have hβb : 4 * β / c ≤ b := hbβ
    have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hβb
    have hβ8 : 8 * β ≤ b := by
      have : 8 * β ≤ 4 * β / c := by rw [le_div_iff₀ hc0]; nlinarith
      linarith
    have hcb : c * b ≤ b / 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hb0.le]
    have hcb0 : 0 < c * b := by positivity
    have h2β : 2 * β ≤ c * b / 2 := by
      have := (div_le_iff₀ hc0).mp hβb
      linarith
    refine ⟨3 - 3 * b / 4, 3 - c * b / 2, by linarith, by linarith, by linarith, ?_, ?_,
      by linarith, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hcb0.le]
    · linarith
    · intro h hh hh'
      have hβκ : β ≤ c * b / 4 := by
        rw [le_div_iff₀ (by norm_num)]
        have := (div_le_iff₀ hc0).mp hβb
        linarith
      exact hdens (κ := c * b / 4) hβκ (by linarith) hh
        (hfine (3 - 3 * b / 4) h le_rfl hh hh')

end Cerny.Effective.C1
