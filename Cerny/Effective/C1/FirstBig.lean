module

public import Cerny.Effective.C1.First
public import Cerny.Effective.C1.Big

/-!
# `first_data` above one threshold

`first_data` above `big K (s · tol)` and `(K/s)^K log(2/τ) ≤ log n`, with `s ≤ ζ`. This is the
form that `first_at` uses (hypothesis `s ≤ ζ`, threshold `big K (s * tol)`, no integer
relation with the first window). The exponent `E = 2432` of the
window scale is kept symbolic in the arithmetic.
-/

@[expose] public section

namespace Cerny.Effective.C1

open Cerny

universe u

/-- `n^κ ≥ 4/τ` from `κ log n ≥ 2 log (2/τ)`. -/
theorem rpow_ge_of_log {κ τ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (h : 2 * Real.log (2 / τ) ≤ κ * Real.log n) : 4 / τ ≤ (n : ℝ) ^ κ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.rpow_def_of_pos hn0]
  have h4 : Real.log (4 / τ) ≤ 2 * Real.log (2 / τ) := by
    rw [← Real.log_rpow (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [show ((2 / τ) ^ (2 : ℝ)) = (2 / τ) ^ 2 by norm_num, div_pow]
    rw [div_le_div_iff₀ hτ (by positivity)]
    nlinarith
  calc 4 / τ = Real.exp (Real.log (4 / τ)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (Real.log n * κ) := Real.exp_le_exp.mpr (by linarith)

/-- The threshold scale: `(σ/K₁)^{2K₁} ≤ ν σ / 400` for `ν = (s/2)^{E+1}/2^{19}`, `σ ≤ s ≤ 1`,
`K₁ = 2048 (E + 2)`, `E ≥ 1`. -/
theorem first_scale {E : ℕ} (hE : 1 ≤ E) {s σ : ℝ} (hσ : 0 < σ) (hσs : σ ≤ s) (hs1 : s ≤ 1) :
    (σ / ((2048 * (E + 2) : ℕ) : ℝ)) ^ (2 * (2048 * (E + 2))) ≤
      (s / 2) ^ (E + 1) / 2 ^ 19 * σ / 400 := by
  have hK1 : (2048 : ℝ) ≤ ((2048 * (E + 2) : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ E := Nat.cast_nonneg E
    linarith
  have hK0 : (0 : ℝ) < ((2048 * (E + 2) : ℕ) : ℝ) := lt_of_lt_of_le (by norm_num) hK1
  have hσK : σ / ((2048 * (E + 2) : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hK0]; linarith
  have h1 : (σ / ((2048 * (E + 2) : ℕ) : ℝ)) ^ (2 * (2048 * (E + 2))) ≤
      (σ / ((2048 * (E + 2) : ℕ) : ℝ)) ^ (E + 2) :=
    pow_le_pow_of_le_one (by positivity) hσK (by omega)
  refine h1.trans ?_
  have h2 : σ ^ (E + 1) ≤ s ^ (E + 1) := pow_le_pow_left₀ hσ.le hσs _
  have h3 : (2 : ℝ) ^ (E + 1) * (2 ^ 19 * 400) ≤ ((2048 * (E + 2) : ℕ) : ℝ) ^ (E + 2) := by
    have h4 : (2 : ℝ) ^ 19 * 400 ≤ 2 ^ 28 := by norm_num
    calc (2 : ℝ) ^ (E + 1) * (2 ^ 19 * 400) ≤ 2 ^ (E + 1) * 2 ^ 28 :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 ^ (E + 29) := by rw [← pow_add]
      _ ≤ 2 ^ (11 * (E + 2)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (2048 : ℝ) ^ (E + 2) := by rw [pow_mul]; norm_num
      _ ≤ ((2048 * (E + 2) : ℕ) : ℝ) ^ (E + 2) := pow_le_pow_left₀ (by norm_num) hK1 _
  rw [div_pow, div_pow]
  rw [show (s ^ (E + 1) / 2 ^ (E + 1) / 2 ^ 19 * σ / 400) =
    s ^ (E + 1) * σ / (2 ^ (E + 1) * (2 ^ 19 * 400)) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ σ (E + 1)]
  have h5 : 0 ≤ σ ^ (E + 1) * σ := by positivity
  calc σ ^ (E + 1) * σ * (2 ^ (E + 1) * (2 ^ 19 * 400)) ≤
      σ ^ (E + 1) * σ * ((2048 * (E + 2) : ℕ) : ℝ) ^ (E + 2) := mul_le_mul_of_nonneg_left h3 h5
    _ ≤ s ^ (E + 1) * σ * ((2048 * (E + 2) : ℕ) : ℝ) ^ (E + 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right h2 hσ.le

variable {ι : Type u} {n : ℕ}

/-- The size conditions of `first_data` above one threshold. -/
theorem first_sizes (E : ℕ) (hE1 : 1 ≤ E) (K : ℕ) (hKdef : K = 8192 * (E + 2))
    {ζ s tol t τ : ℝ} {L : ℕ} (hs : 0 < s) (hsζ : s ≤ ζ) (hs1 : s ≤ 1)
    (htol : 0 < tol) (htols : tol ≤ s) (ht1 : 1 < t) (ht2 : t ≤ 2 - s) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hscale : (s / 2) ^ E ≤ (1 / 2 ^ 19 : ℝ) ^ (128 * L))
    (n : ℕ) (hn : big K (s * tol) ≤ n)
    (hlogτ : ((K : ℝ) / s) ^ K * Real.log (2 / τ) ≤ Real.log n) :
    2 ≤ n ∧ (s / 2) ^ (E + 1) ≤ (1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) ∧
      4 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2)) ∧
      2 ≤ (n : ℝ) ^ ((2 - t) / 2) ∧
      40 ≤ (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19) ∧
      4 / tol ≤ (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19) ∧
      4 / τ ≤ (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19) ∧
      400 / ζ ≤ (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19) ∧
      18 * Real.log n ≤ (n : ℝ) ^ ((1 / 2 ^ 19 : ℝ) ^ (128 * L) * ((2 - t) / 2) / 2 ^ 19) := by
  set w₃ := (2 - t) / 2 with hw₃
  have hw₃s : s / 2 ≤ w₃ := by rw [hw₃]; linarith
  have hw0 : (0 : ℝ) < w₃ := by linarith
  set κ' := (1 / 2 ^ 19 : ℝ) ^ (128 * L) * w₃ with hκ'
  set κ₀ := κ' / 2 ^ 19 with hκ₀
  set σ := s * tol with hσ
  have hσ0 : 0 < σ := by positivity
  have hσs : σ ≤ s := by rw [hσ]; nlinarith
  have hσ1 : σ ≤ 1 := by linarith
  have hσtol : σ ≤ tol := by rw [hσ]; nlinarith
  have hP1 : (1 / 2 ^ 19 : ℝ) ^ (128 * L) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hκ'ge : (s / 2) ^ (E + 1) ≤ κ' := by
    rw [hκ', pow_succ]
    exact mul_le_mul hscale hw₃s (by positivity) (by positivity)
  have hκ₀ge : (s / 2) ^ (E + 1) / 2 ^ 19 ≤ κ₀ := div_le_div_of_nonneg_right hκ'ge (by positivity)
  have hκ₀0 : 0 < κ₀ := lt_of_lt_of_le (by positivity) hκ₀ge
  have hκ'w : κ' ≤ w₃ := by rw [hκ']; nlinarith
  have hκ₀κ' : κ₀ ≤ κ' := by
    rw [hκ₀]; exact div_le_self (lt_of_lt_of_le (by positivity) hκ'ge).le (by norm_num)
  have hκ₀1 : κ₀ ≤ 1 := by linarith
  have hsc := first_scale hE1 hσ0 hσs hs1
  have hb : ∀ x : ℝ, (s / 2) ^ (E + 1) / 2 ^ 19 * σ / 400 ≤ x → big 2 x ≤ n := fun x hx =>
    (big_poly (K₁ := 2048 * (E + 2)) (by omega) hσ0 (hsc.trans hx)).trans
      (by rw [show 4 * (2048 * (E + 2)) = K by rw [hKdef]; ring]; exact hn)
  have hx1 : (s / 2) ^ (E + 1) / 2 ^ 19 * σ / 400 ≤ κ₀ * σ / 400 := by
    have := mul_le_mul_of_nonneg_right hκ₀ge hσ0.le
    linarith
  have hx2 : κ₀ * σ / 400 ≤ κ₀ / 18 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  have hx3 : κ₀ / 18 ≤ κ₀ / 16 := div_le_div_of_nonneg_left hκ₀0.le (by norm_num) (by norm_num)
  have hn3 := three_le_of_big (by positivity) (by linarith) (hb _ (hx1.trans (hx2.trans hx3)))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hBig : 400 / σ ≤ (n : ℝ) ^ κ₀ :=
    le_rpow_of_big (K := 2) le_rfl hκ₀0 hκ₀1 (L := 400 / σ)
      (by rw [le_div_iff₀ hσ0]; linarith) (hb _ (by rw [div_div_eq_mul_div]; exact hx1))
  have hpow : ∀ e : ℝ, κ₀ ≤ e → (n : ℝ) ^ κ₀ ≤ (n : ℝ) ^ e :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hn1 he
  have h400 : 400 ≤ 400 / σ := by rw [le_div_iff₀ hσ0]; linarith
  have hK : (16384 : ℝ) ≤ K := by
    rw [hKdef]; push_cast
    have : (0 : ℝ) ≤ E := Nat.cast_nonneg E
    linarith
  have hKE : E + 1 ≤ K := by rw [hKdef]; omega
  have hKs : (1 : ℝ) ≤ K / s := by rw [le_div_iff₀ hs]; linarith
  refine ⟨by omega, hκ'ge, (clog_le_rpow hκ₀0 hκ₀1 (hb _ (hx1.trans (hx2.trans hx3)))).trans
    (hpow _ hκ₀κ'), ?_, by linarith, ?_, ?_, ?_,
    (log_lt_rpow_of_big (K := 2) le_rfl hκ₀0 hκ₀1 (M := 18) (by norm_num)
      (hb _ (hx1.trans hx2))).le⟩
  · have := hpow w₃ (hκ₀κ'.trans hκ'w); linarith
  · refine le_trans ?_ hBig
    calc 4 / tol ≤ 4 / σ := div_le_div_of_nonneg_left (by norm_num) hσ0 hσtol
      _ ≤ 400 / σ := div_le_div_of_nonneg_right (by norm_num) hσ0.le
  · apply rpow_ge_of_log (show 1 ≤ n by omega) hτ hτ1
    have hl2 : 0 ≤ Real.log (2 / τ) := Real.log_nonneg (by rw [le_div_iff₀ hτ]; linarith)
    have hprod : 2 ≤ κ₀ * ((K : ℝ) / s) ^ K := by
      have h1 : (s / 2) ^ (E + 1) / 2 ^ 19 * ((K : ℝ) / s) ^ (E + 1) =
          ((K : ℝ) / 2) ^ (E + 1) / 2 ^ 19 := by
        rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; field_simp
      have h2 : (2 : ℝ) ≤ ((K : ℝ) / 2) ^ (E + 1) / 2 ^ 19 := by
        rw [le_div_iff₀ (by positivity)]
        have h3 : (8192 : ℝ) ≤ (K : ℝ) / 2 := by
          rw [le_div_iff₀ (by norm_num)]; linarith
        have h4 : ((K : ℝ) / 2) ^ 2 ≤ ((K : ℝ) / 2) ^ (E + 1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have h5 : (8192 : ℝ) ^ 2 ≤ ((K : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2
        have h6 : (2 : ℝ) * 2 ^ 19 ≤ 8192 ^ 2 := by norm_num
        linarith
      have hKpow : ((K : ℝ) / s) ^ (E + 1) ≤ ((K : ℝ) / s) ^ K := pow_le_pow_right₀ hKs hKE
      calc (2 : ℝ) ≤ (s / 2) ^ (E + 1) / 2 ^ 19 * ((K : ℝ) / s) ^ (E + 1) := by rw [h1]; exact h2
        _ ≤ κ₀ * ((K : ℝ) / s) ^ K := mul_le_mul hκ₀ge hKpow (by positivity) hκ₀0.le
    calc 2 * Real.log (2 / τ) ≤ κ₀ * ((K : ℝ) / s) ^ K * Real.log (2 / τ) :=
          mul_le_mul_of_nonneg_right hprod hl2
      _ = κ₀ * (((K : ℝ) / s) ^ K * Real.log (2 / τ)) := by ring
      _ ≤ κ₀ * Real.log n := mul_le_mul_of_nonneg_left hlogτ hκ₀0.le
  · exact le_trans (div_le_div_of_nonneg_left (by norm_num) hσ0 (hσs.trans hsζ)) hBig

/-- `(s/K)^K ≤ (s/2)^{E+1}/80` for `K ≥ 160`, `K ≥ E + 1`. -/
theorem first_xi {E K : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hK : (160 : ℝ) ≤ K)
    (hKE : E + 1 ≤ K) : (s / K) ^ K ≤ (s / 2) ^ (E + 1) / 80 := by
  have hK0 : (0 : ℝ) < K := lt_of_lt_of_le (by norm_num) hK
  have hsK : s / K ≤ 1 := by rw [div_le_one hK0]; linarith
  have h2 : (s / K) ^ K ≤ (s / K) ^ (E + 1) := pow_le_pow_of_le_one (by positivity) hsK hKE
  refine h2.trans ?_
  rw [div_pow, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : (2 : ℝ) ^ (E + 1) * 80 ≤ (K : ℝ) ^ (E + 1) := by
    calc (2 : ℝ) ^ (E + 1) * 80 ≤ 2 ^ (E + 1) * 80 ^ (E + 1) :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
      _ = 160 ^ (E + 1) := by rw [← mul_pow]; norm_num
      _ ≤ (K : ℝ) ^ (E + 1) := pow_le_pow_left₀ (by norm_num) hK _
  have : 0 ≤ s ^ (E + 1) := by positivity
  nlinarith

/-- `first_data` above one threshold, with the window-scale exponent `E` symbolic. -/
theorem first_big_gen (E : ℕ) (hE1 : 1 ≤ E)
    (hEscale : ∀ (s : ℝ) (L : ℕ), 0 < s → (2 : ℝ) ^ L ≤ 2 / s →
      (s / 2) ^ E ≤ (1 / 2 ^ 19 : ℝ) ^ (128 * L))
    (ζ s tol t τ : ℝ) (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) (hs : 0 < s) (hsζ : s ≤ ζ)
    (htol : 0 < tol) (htols : tol ≤ s) (ht1 : 1 < t) (ht2 : t ≤ 2 - s) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (n : ℕ) (hn : big (8192 * (E + 2)) (s * tol) ≤ n)
    (hlogτ : ((((8192 * (E + 2)) : ℕ) : ℝ) / s) ^ (8192 * (E + 2)) * Real.log (2 / τ) ≤
      Real.log n)
    (A : DFA ι (Fin n)) (hc : A.StronglyConnected) (hsy : A.Synchronizing)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold)
    (hm : HasMixer A (powerBudget n t) ((n : ℝ) ^ (-12 : ℝ))) :
    ∃ (ξ : ℝ) (a : List ι) (G : Stat.Draw ι),
      (s / ((8192 * (E + 2)) : ℕ)) ^ (8192 * (E + 2)) ≤ ξ ∧ ξ ≤ 1 / 4 ∧ t < 2 - 40 * ξ ∧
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
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = 8192 * (E + 2) := ⟨_, rfl⟩
  rw [← hKdef] at hn hlogτ ⊢
  have hL : 1 < 2 ^ (Nat.log 2 ⌊1 / ζ⌋₊ + 1) * ζ := two_pow_levels hζ
  have hLs : (2 : ℝ) ^ (Nat.log 2 ⌊1 / ζ⌋₊ + 1) ≤ 2 / s :=
    (two_pow_levels_le hζ (by linarith)).trans (div_le_div_of_nonneg_left (by norm_num) hs hsζ)
  obtain ⟨hn2, hκ'ge, hlog, hroom, h40, hκtol, hκτ, hκζ, hκlog⟩ :=
    first_sizes E hE1 K hKdef hs hsζ (by linarith) htol htols ht1 ht2 hτ hτ1
      (hEscale s _ hs hLs) n hn hlogτ
  obtain ⟨ξ, a, G, hξlo, hξhi, hrest⟩ :=
    first_data A hc hsy hn2 hζ hL ht ht1 (by linarith) htol hτ hm hlog hroom h40 hκtol hκτ
      hκζ hκlog
  have hK : (160 : ℝ) ≤ K := by
    rw [hKdef]; push_cast
    have : (0 : ℝ) ≤ E := Nat.cast_nonneg E
    linarith
  refine ⟨ξ, a, G, ?_, by linarith, by linarith, hrest⟩
  refine (first_xi (E := E) hs (by linarith) hK (by rw [hKdef]; omega)).trans
    (le_trans ?_ hξlo)
  exact div_le_div_of_nonneg_right hκ'ge (by norm_num)

end Cerny.Effective.C1
