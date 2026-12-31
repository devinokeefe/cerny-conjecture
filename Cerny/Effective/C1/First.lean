module

public import Cerny.Main
public import Cerny.Effective.C1.PreTwoChart

/-!
# The chart below the quadratic scale: `FirstAt` at one size

The pre-two window (`pretwo_window`) and the chart below `n^2` (`PreTwoChart`) give every
field of `FirstAt` and `CoarseBelowTwo`,
with `ξ = w/80` and explicit size conditions at the exponent `κ = 5ξ/2^15`.
-/

@[expose] public section

namespace Cerny.Effective.C1

open Cerny

universe u

variable {ι : Type u} {n : ℕ}

/-- `log₂ n ≤ 2 log n`. -/
theorem log2_le {n : ℕ} (hn1 : (1 : ℝ) ≤ n) : Real.log n / Real.log 2 ≤ 2 * Real.log n := by
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢; linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The chart word and its route. -/
theorem first_word (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hn : 2 ≤ n) {ζ t ξ κ : ℝ} (hζ : 0 < ζ) (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold)
    (ht1 : 1 < t) (hξ : 0 < ξ) (hξt : 80 * ξ ≤ (2 - t) / 2) (hκ0 : 0 < κ) (hκ : κ ≤ ξ / 2)
    (hm : HasMixer A (powerBudget n t) ((n : ℝ) ^ (-12 : ℝ)))
    (hco : 128 * (A.rankR (powerBudget n (2 - 80 * ξ)) - A.rankR (powerBudget n (2 - 2 * ξ))) ≤
      A.rankR (powerBudget n (2 - 2 * ξ)))
    (hroom : 2 ≤ (n : ℝ) ^ ((2 - t) / 2)) (hn400 : 400 / ζ ≤ n)
    (h40 : 40 ≤ (n : ℝ) ^ κ) (hκlog : 18 * Real.log n ≤ (n : ℝ) ^ κ) :
    ∃ (a : List ι) (G : Stat.Draw ι),
      A.PriceMinimizer ((n : ℝ) ^ (1 - (2 - 4 * ξ))) a ∧
      A.rankR (powerBudget n (2 - 2 * ξ)) ≤ A.rank a ∧
      (A.rank a : ℝ) ≤ A.rankR (powerBudget n (2 - 30 * ξ)) + (n : ℝ) ^ (1 - 26 * ξ) ∧
      ζ * n ≤ A.rank a ∧ a.length ≤ powerBudget n (2 - 20 * ξ) ∧
      Rowan.Route A (A.fullImage a) G (2 * powerBudget n (2 - 20 * ξ))
        (powerBudget n (1 - 6 * ξ)) ((n : ℝ) ^ (-12 : ℝ)) ∧
      ((2 * powerBudget n (2 - 20 * ξ) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 - 10 * ξ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hpowκ : ∀ e : ℝ, κ ≤ e → (n : ℝ) ^ κ ≤ (n : ℝ) ^ e :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hn1 he
  have hp : (0 : ℝ) ≤ (n : ℝ) ^ (1 - (2 - 4 * ξ)) := by positivity
  obtain ⟨a, ha⟩ := A.exists_priceMinimizer hp
  have h40' : 40 ≤ (n : ℝ) ^ (2 * ξ) := h40.trans (hpowκ _ (by linarith))
  obtain ⟨hlo, hup⟩ := pretwo_rank A hn (by linarith) ha h40'
  have hfloor : ζ * n ≤ A.rankR (powerBudget n (2 - 2 * ξ)) := by
    apply rank_floor_pow A hs ht
    have h1 : (n : ℝ) ^ (2 - 2 * ξ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h2 : 2 ≤ ζ * n := by
      have : 400 ≤ ζ * n := by rwa [div_le_iff₀' hζ] at hn400
      linarith
    have h3 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := by norm_num
    rw [h3] at h1
    nlinarith
  have hcomp := mixer_comparison A hc (by omega) hm
  have hL0 : ((powerBudget n t + n : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 - 30 * ξ) := by
    push_cast
    have h1 : (powerBudget n t : ℝ) ≤ (n : ℝ) ^ t := powerBudget_le t
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ t := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 ht1.le
    have h3 : (n : ℝ) ^ t * (n : ℝ) ^ ((2 - t) / 2) ≤ (n : ℝ) ^ (2 - 30 * ξ) := by
      rw [← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have : 0 ≤ (n : ℝ) ^ t := by positivity
    nlinarith
  have hco2 : 64 * (A.rankR (powerBudget n (2 - 30 * ξ)) - A.rankR (powerBudget n (2 - 2 * ξ))) ≤
      A.rankR (powerBudget n (2 - 2 * ξ)) / 2 := by
    have m1 := A.rankR_antitone (powerBudget_mono hn1 (show 2 - 80 * ξ ≤ 2 - 30 * ξ by linarith))
    linarith
  have h9 : 9 * (Real.log n / Real.log 2) ≤ (n : ℝ) ^ (10 * ξ) := by
    have h1 := log2_le hn1
    have h2 := hpowκ (10 * ξ) (by linarith)
    linarith
  have hshort := pretwo_short A hcomp hn hξ (by linarith) ha hL0 hco2 h40' h9
  have hBt : powerBudget n t ≤ powerBudget n (2 - 20 * ξ) :=
    powerBudget_mono hn1 (by linarith)
  have hroom' : ((2 * powerBudget n (2 - 20 * ξ) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 - 10 * ξ) := by
    push_cast
    have h1 : (powerBudget n (2 - 20 * ξ) : ℝ) ≤ (n : ℝ) ^ (2 - 20 * ξ) := powerBudget_le _
    have h2 : 2 ≤ (n : ℝ) ^ (10 * ξ) := by
      have := hpowκ (10 * ξ) (by linarith); linarith
    have e : (n : ℝ) ^ (2 - 10 * ξ) = (n : ℝ) ^ (10 * ξ) * (n : ℝ) ^ (2 - 20 * ξ) := by
      rw [← Real.rpow_add hn0]; ring_nf
    rw [e]
    have : 0 ≤ (n : ℝ) ^ (2 - 20 * ξ) := by positivity
    nlinarith
  obtain ⟨G, hG⟩ := Rowan.cheap_draw hn1 (hm.mono hBt le_rfl) hshort hroom' ha
  exact ⟨a, G, ha, hlo, hup, hfloor.trans hlo, hshort, hG, hroom'⟩

/-- The fine and power errors from one size condition. -/
theorem first_errs {κ e tol τ ζ : ℝ} (hn : 1 ≤ n) (hκ1 : κ ≤ 1) (hκe : κ ≤ e) (htol : 0 < tol)
    (hτ : 0 < τ) (hζ : 0 < ζ) (hκtol : 4 / tol ≤ (n : ℝ) ^ κ) (hκτ : 4 / τ ≤ (n : ℝ) ^ κ)
    (hκζ : 400 / ζ ≤ (n : ℝ) ^ κ) :
    (1 + (n : ℝ) ^ (1 - κ) / 6) / n ≤ tol / 2 ∧ (1 + (n : ℝ) ^ (1 - κ) / 6) / n ≤ τ / 2 ∧
      (1 + (n : ℝ) ^ (1 - κ) / 6) / n ≤ ζ / 200 ∧ (n : ℝ) ^ (1 - e) / n ≤ tol / 4 ∧
      (n : ℝ) ^ (1 - e) / n ≤ τ / 4 ∧ (n : ℝ) ^ (1 - e) / n ≤ ζ / 400 := by
  refine ⟨fine_err hn (by positivity) hκ1 ?_, fine_err hn (by positivity) hκ1 ?_,
    fine_err hn (by positivity) hκ1 ?_, pow_err hn (by positivity) hκe ?_,
    pow_err hn (by positivity) hκe ?_, pow_err hn (by positivity) hκe ?_⟩
  · rw [div_div_eq_mul_div, show 2 * 2 / tol = 4 / tol by ring]; exact hκtol
  · rw [div_div_eq_mul_div, show 2 * 2 / τ = 4 / τ by ring]; exact hκτ
  · rw [div_div_eq_mul_div, show 2 * 200 / ζ = 400 / ζ by ring]; exact hκζ
  · rw [one_div_div]; exact hκtol
  · rw [one_div_div]; exact hκτ
  · rw [one_div_div]; exact hκζ

/-- Every field of `FirstAt` and `CoarseBelowTwo` on a pre-two window of width `80 ξ`. -/
theorem first_core (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hn : 2 ≤ n) {ζ t ξ tol τ : ℝ} (hζ : 0 < ζ) (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold)
    (ht1 : 1 < t) (hξ : 0 < ξ) (hξt : 80 * ξ ≤ (2 - t) / 2) (htol : 0 < tol) (hτ : 0 < τ)
    (hm : HasMixer A (powerBudget n t) ((n : ℝ) ^ (-12 : ℝ)))
    (hco : 128 * (A.rankR (powerBudget n (2 - 80 * ξ)) -
      A.rankR (powerBudget n (2 - 5 * ξ / 2 ^ 15))) ≤ A.rankR (powerBudget n (2 - 5 * ξ / 2 ^ 15)))
    (hfine : ∀ h h' : ℝ, 2 - 40 * ξ ≤ h → h ≤ h' → h' ≤ 2 - 40 * (1 / 2 ^ 17) * ξ →
      A.rankR (powerBudget n h) - A.rankR (powerBudget n h') ≤
        1 + (n : ℝ) ^ (1 - 5 * ξ / 2 ^ 15) / 6)
    (hroom : 2 ≤ (n : ℝ) ^ ((2 - t) / 2)) (h40 : 40 ≤ (n : ℝ) ^ (5 * ξ / 2 ^ 15))
    (hκtol : 4 / tol ≤ (n : ℝ) ^ (5 * ξ / 2 ^ 15)) (hκτ : 4 / τ ≤ (n : ℝ) ^ (5 * ξ / 2 ^ 15))
    (hκζ : 400 / ζ ≤ (n : ℝ) ^ (5 * ξ / 2 ^ 15))
    (hκlog : 18 * Real.log n ≤ (n : ℝ) ^ (5 * ξ / 2 ^ 15)) :
    ∃ (a : List ι) (G : Stat.Draw ι),
      |(A.rank a : ℝ) / n - A.rankR (powerBudget n (2 - 40 * ξ)) / n| ≤ tol ∧
      Rowan.Route A (A.fullImage a) G (2 * powerBudget n (2 - 20 * ξ))
        (powerBudget n (1 - 6 * ξ)) ((n : ℝ) ^ (-12 : ℝ)) ∧
      ((2 * powerBudget n (2 - 20 * ξ) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 - 10 * ξ) ∧
      (powerBudget n (1 - 6 * ξ) : ℝ) * (n : ℝ) ^ ξ ≤ A.rank a ∧
      (n : ℝ) ^ (-12 : ℝ) * (n : ℝ) ^ 4 ≤ 1 ∧
      (∀ v : List ι, v.length ≤ powerBudget n (2 - ξ) →
        (((A.rank a - (A.act (A.fullImage a) (v ++ a)).card : ℕ) : ℝ) ≤ τ * n)) ∧
      a.length ≤ powerBudget n (2 - 20 * ξ) ∧
      (∀ h, 2 - 40 * ξ ≤ h → h ≤ 2 - 40 * (1 / 2 ^ 17) * ξ →
        |A.rankR (powerBudget n h) / n - A.rankR (powerBudget n (2 - 40 * ξ)) / n| ≤ tol) ∧
      (∀ u : ℝ, ξ / 3000 ≤ u → u ≤ 30 * ξ →
        10 * ((A.rank a : ℝ) - A.rankR (powerBudget n (2 - u)) + 1) ≤ A.rank a ∧
          99 / 100 * (A.rank a : ℝ) ≤ A.rankR (powerBudget n (2 - u))) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hκ0 : 0 < 5 * ξ / 2 ^ 15 := by positivity
  have hκ : 5 * ξ / 2 ^ 15 ≤ ξ / 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  have hξ1 : ξ ≤ 1 / 160 := by linarith
  have hpowκ : ∀ e : ℝ, 5 * ξ / 2 ^ 15 ≤ e → (n : ℝ) ^ (5 * ξ / 2 ^ 15) ≤ (n : ℝ) ^ e :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hn1 he
  have hκn : (n : ℝ) ^ (5 * ξ / 2 ^ 15) ≤ n := by
    simpa using hpowκ 1 (by linarith)
  have hn400 : 400 / ζ ≤ n := hκζ.trans hκn
  have hco' : 128 * (A.rankR (powerBudget n (2 - 80 * ξ)) - A.rankR (powerBudget n (2 - 2 * ξ))) ≤
      A.rankR (powerBudget n (2 - 2 * ξ)) := by
    have m := A.rankR_antitone (powerBudget_mono hn1
      (show 2 - 2 * ξ ≤ 2 - 5 * ξ / 2 ^ 15 by linarith))
    linarith
  obtain ⟨a, G, ha, hlo, hup, hrank, hshort, hG, hroom'⟩ :=
    first_word A hc hs hn hζ ht ht1 hξ hξt hκ0 hκ hm hco' hroom hn400 h40 hκlog
  obtain ⟨hEtol, hEτ, hEζ, hPtol, hPτ, hPζ⟩ :=
    first_errs (e := 26 * ξ) (show 1 ≤ n by omega) (by linarith) (by linarith) htol hτ hζ
      hκtol hκτ hκζ
  have hend : ∀ {x : ℝ}, x ≤ 2 - ξ / 3000 → x ≤ 2 - 40 * (1 / 2 ^ 17) * ξ := by
    intro x hx
    have : 40 * (1 / 2 ^ 17) * ξ ≤ ξ / 3000 := by
      rw [show 40 * (1 / 2 ^ 17 : ℝ) * ξ = ξ * (40 / 2 ^ 17) by ring]
      rw [div_eq_mul_one_div ξ 3000]
      exact mul_le_mul_of_nonneg_left (by norm_num) hξ.le
    linarith
  refine ⟨a, G, ?_, hG, hroom', ?_, ?_, ?_, hshort, ?_, ?_⟩
  · exact fc_density A hn0 htol.le hlo hup
      (A.rankR_antitone (powerBudget_mono hn1 (by linarith)))
      (hfine _ _ le_rfl (by linarith) (hend (by linarith))) hEtol hPtol
  · exact fc_deficit A hn1 hζ hrank (by
      refine le_trans ?_ (hκζ.trans (hpowκ _ (by linarith)))
      exact div_le_div_of_nonneg_right (by norm_num) hζ.le)
  · rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  · intro v hv
    have h3 : 3 ≤ (n : ℝ) ^ (ξ / 2) := by
      have := hpowκ (ξ / 2) hκ; linarith
    exact fc_returns A hn hξ hτ.le hshort hup h3
      (hfine _ _ (by linarith) (by linarith) (hend (by linarith))) rfl hEτ hPτ v hv
  · intro h hh hh'
    exact fc_flat A hn1 hh (hfine _ _ le_rfl hh hh') hEtol
  · intro u hu1 hu2
    exact fc_coarse A hn0 hζ hrank hup
      (hfine _ _ (by linarith) (by linarith) (hend (by linarith))) hEζ hPζ hn400

end Cerny.Effective.C1

namespace Cerny.Effective.C1

open Cerny

universe u

variable {ι : Type u} {n : ℕ}

/-- `FirstAt` at one size with explicit size conditions: the pre-two window and every field of
`FirstAt` and `CoarseBelowTwo`. Here `w₃ = (2 - t)/2`, and `κ₀ = (2^{-19})^{128 L} w₃ / 2^{19}`
bounds the smallest exponent used. -/
theorem first_data (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hn : 2 ≤ n) {ζ t tol τ : ℝ} {L : ℕ} (hζ : 0 < ζ) (hL : 1 < 2 ^ L * ζ)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold) (ht1 : 1 < t) (ht2 : t < 2) (htol : 0 < tol)
    (hτ : 0 < τ) (hm : HasMixer A (powerBudget n t) ((n : ℝ) ^ (-12 : ℝ)))
    (hlog : 4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2)))
    (hroom : 2 ≤ (n : ℝ) ^ ((2 - t) / 2))
    (h40 : 40 ≤ (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19))
    (hκtol : 4 / tol ≤ (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19))
    (hκτ : 4 / τ ≤ (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19))
    (hκζ : 400 / ζ ≤ (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19))
    (hκlog : 18 * Real.log n ≤
      (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19)) :
    ∃ (ξ : ℝ) (a : List ι) (G : Stat.Draw ι),
      (1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 80 ≤ ξ ∧ ξ ≤ (2 - t) / 160 ∧
      |(A.rank a : ℝ) / n - A.rankR (powerBudget n (2 - 40 * ξ)) / n| ≤ tol ∧
      Rowan.Route A (A.fullImage a) G (2 * powerBudget n (2 - 20 * ξ))
        (powerBudget n (1 - 6 * ξ)) ((n : ℝ) ^ (-12 : ℝ)) ∧
      ((2 * powerBudget n (2 - 20 * ξ) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 - 10 * ξ) ∧
      (powerBudget n (1 - 6 * ξ) : ℝ) * (n : ℝ) ^ ξ ≤ A.rank a ∧
      (n : ℝ) ^ (-12 : ℝ) * (n : ℝ) ^ 4 ≤ 1 ∧
      (∀ v : List ι, v.length ≤ powerBudget n (2 - ξ) →
        (((A.rank a - (A.act (A.fullImage a) (v ++ a)).card : ℕ) : ℝ) ≤ τ * n)) ∧
      a.length ≤ powerBudget n (2 - 20 * ξ) ∧
      (∀ h, 2 - 40 * ξ ≤ h → h ≤ 2 - 40 * (1 / 2 ^ 17) * ξ →
        |A.rankR (powerBudget n h) / n - A.rankR (powerBudget n (2 - 40 * ξ)) / n| ≤ tol) ∧
      (∀ u : ℝ, ξ / 3000 ≤ u → u ≤ 30 * ξ →
        10 * ((A.rank a : ℝ) - A.rankR (powerBudget n (2 - u)) + 1) ≤ A.rank a ∧
          99 / 100 * (A.rank a : ℝ) ≤ A.rankR (powerBudget n (2 - u))) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hw3 : 0 < (2 - t) / 2 := by linarith
  have hκn : (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show
      (1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19 ≤ 1 by
        have : (1 / 2 ^ 19 : ℝ) ^ (128 * L) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        rw [div_le_one (by positivity)]
        nlinarith)
  have hfl : 2 / ζ ≤ (n : ℝ) := by
    refine le_trans ?_ (hκζ.trans hκn)
    exact div_le_div_of_nonneg_right (by norm_num) hζ.le
  obtain ⟨w, hwβ, hww, hco, hfine⟩ :=
    pretwo_window A hc hs hn hζ hL ht ht1 hw3 le_rfl hm hlog hroom hfl
  set ξ := w / 80 with hξ
  have hw : w = 80 * ξ := by rw [hξ]; ring
  have hξ0 : 0 < ξ := by
    have : 0 < (1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) := by positivity
    rw [hξ]; linarith
  have hκ : w / 2 ^ 19 = 5 * ξ / 2 ^ 15 := by rw [hw]; ring
  have hκβ : (1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19 ≤ 5 * ξ / 2 ^ 15 := by
    rw [← hκ]; exact div_le_div_of_nonneg_right hwβ (by positivity)
  have hmono := fun y (hy : y ≤ _) => hy.trans (Real.rpow_le_rpow_of_exponent_le hn1 hκβ)
  rw [hκ, hw] at hco
  have hfine' : ∀ h h' : ℝ, 2 - 40 * ξ ≤ h → h ≤ h' → h' ≤ 2 - 40 * (1 / 2 ^ 17) * ξ →
      A.rankR (powerBudget n h) - A.rankR (powerBudget n h') ≤
        1 + (n : ℝ) ^ (1 - 5 * ξ / 2 ^ 15) / 6 := by
    intro h h' hh hhh hh'
    rw [← hκ]
    exact hfine h h' (by rw [hw]; linarith) hhh (by rw [hκ]; linarith)
  obtain ⟨a, G, hrest⟩ := first_core A hc hs hn hζ ht ht1 hξ0 (by rw [hw] at hww; linarith)
    htol hτ hm hco hfine' hroom (hmono _ h40) (hmono _ hκtol) (hmono _ hκτ) (hmono _ hκζ)
    (hmono _ hκlog)
  exact ⟨ξ, a, G, by rw [hξ]; exact div_le_div_of_nonneg_right hwβ (by norm_num),
    by rw [hξ]; linarith, hrest⟩

end Cerny.Effective.C1

namespace Cerny.Effective.C1

open Cerny

universe u

/-- `2^{levels ζ} ≤ 2/ζ`. -/
theorem two_pow_levels_le {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    (2 : ℝ) ^ (Nat.log 2 ⌊1 / ζ⌋₊ + 1) ≤ 2 / ζ := by
  have hm : 1 ≤ ⌊1 / ζ⌋₊ := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hζ]; linarith)
  have h1 := Nat.pow_log_le_self 2 (show ⌊1 / ζ⌋₊ ≠ 0 by omega)
  have h2 : (2 : ℝ) ^ Nat.log 2 ⌊1 / ζ⌋₊ ≤ ⌊1 / ζ⌋₊ := by exact_mod_cast h1
  have h3 : (⌊1 / ζ⌋₊ : ℝ) ≤ 1 / ζ := Nat.floor_le (by positivity)
  rw [pow_succ]
  have : 2 / ζ = 1 / ζ * 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (h2.trans h3) (by norm_num)

end Cerny.Effective.C1
