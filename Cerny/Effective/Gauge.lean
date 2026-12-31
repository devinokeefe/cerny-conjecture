module

public import Cerny.Targets

/-!
# Gauges for explicit constants

Every explicit step of the effective proof is stated with three shapes of constants.
`K` is an absolute constant, chosen once for each step.

* `expo K α = exp (-K/α)`: the loss of a private-state descent at density `α`.
* `(s / K) ^ K`: a polynomial loss in an exponent scale `s`.
* `big K s = exp ((K/s)^K)`: a size threshold for an exponent scale `s`.

The final threshold has the shape `huge c ε = exp (exp (c/ε))`. The lemmas here show that
the shapes compose: a polynomial loss of a descent loss is again a descent loss, and the
threshold of a descent loss is doubly exponential.
-/

@[expose] public section

namespace Cerny.Effective

open Real

/-- The loss `exp (-K/α)` of a private-state descent at density `α`. -/
noncomputable def expo (K : ℕ) (α : ℝ) : ℝ := Real.exp (-((K : ℝ) / α))

/-- The size threshold `exp ((K/s)^K)` for an exponent scale `s`. -/
noncomputable def big (K : ℕ) (s : ℝ) : ℝ := Real.exp (((K : ℝ) / s) ^ K)

/-- The doubly exponential threshold `exp (exp (c/ε))`. -/
noncomputable def huge (c ε : ℝ) : ℝ := Real.exp (Real.exp (c / ε))

theorem expo_pos (K : ℕ) (α : ℝ) : 0 < expo K α := Real.exp_pos _

theorem expo_le_one {K : ℕ} {α : ℝ} (hα : 0 < α) : expo K α ≤ 1 := by
  unfold expo
  rw [Real.exp_le_one_iff, neg_nonpos]
  positivity

theorem expo_mul (K K' : ℕ) (α : ℝ) : expo K α * expo K' α = expo (K + K') α := by
  unfold expo
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

/-- A larger absolute constant gives a smaller descent loss. -/
theorem expo_anti {K K' : ℕ} (h : K ≤ K') {α : ℝ} (hα : 0 < α) : expo K' α ≤ expo K α := by
  unfold expo
  apply Real.exp_le_exp.mpr
  have : (K : ℝ) ≤ K' := by exact_mod_cast h
  have : (K : ℝ) / α ≤ K' / α := div_le_div_of_nonneg_right this hα.le
  linarith

theorem expo_le_quarter {K : ℕ} {ζ : ℝ} (hK : 0 < K) (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) :
    expo K ζ ≤ 1 / 4 := by
  unfold expo
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h4 : 4 ≤ (K : ℝ) / ζ := by rw [le_div_iff₀ hζ]; linarith
  have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc Real.exp (-((K : ℝ) / ζ)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / Real.exp 4 := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / 4 := by gcongr; linarith

/-- A polynomial loss of a descent loss is a descent loss. -/
theorem poly_expo_le {K₁ K₂ : ℕ} (hK₂ : 0 < K₂) {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) :
    expo (K₂ * (K₁ + K₂ + 1)) α * expo (K₂ * (K₁ + K₂ + 1)) β ≤
      (α * β * (expo K₁ α * expo K₁ β) / K₂) ^ K₂ := by
  have hK : (0 : ℝ) < K₂ := by exact_mod_cast hK₂
  set x := α * β * (expo K₁ α * expo K₁ β) / K₂ with hx
  have hx0 : 0 < x := by rw [hx]; have := expo_pos K₁ α; have := expo_pos K₁ β; positivity
  have hlα : -(1 / α) ≤ Real.log α := by
    have := Real.one_sub_inv_le_log_of_pos hα; rw [one_div]; linarith
  have hlβ : -(1 / β) ≤ Real.log β := by
    have := Real.one_sub_inv_le_log_of_pos hβ; rw [one_div]; linarith
  have hlK : Real.log K₂ ≤ K₂ / α := by
    have h1 : Real.log K₂ ≤ K₂ - 1 := Real.log_le_sub_one_of_pos hK
    have h2 : (K₂ : ℝ) ≤ K₂ / α := le_div_self hK.le hα hα1
    linarith
  have hlog : Real.log x = Real.log α + Real.log β - K₁ / α - K₁ / β - Real.log K₂ := by
    have hnum : α * β * (expo K₁ α * expo K₁ β) ≠ 0 := by
      have := expo_pos K₁ α; have := expo_pos K₁ β; positivity
    rw [hx, Real.log_div hnum hK.ne']
    unfold expo
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hα.ne' hβ.ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  have key : -(((K₂ * (K₁ + K₂ + 1) : ℕ) : ℝ) / α) + -(((K₂ * (K₁ + K₂ + 1) : ℕ) : ℝ) / β) ≤
      K₂ * Real.log x := by
    rw [hlog]
    push_cast
    have e1 : ((K₂ : ℝ) * (K₁ + K₂ + 1)) / α = K₂ * (K₁ / α + K₂ / α + 1 / α) := by ring
    have e2 : ((K₂ : ℝ) * (K₁ + K₂ + 1)) / β = K₂ * (K₁ / β + K₂ / β + 1 / β) := by ring
    rw [e1, e2]
    have hb2 : 0 ≤ (K₂ : ℝ) / β := by positivity
    nlinarith
  unfold expo
  rw [← Real.exp_add]
  calc Real.exp _ ≤ Real.exp (K₂ * Real.log x) := Real.exp_le_exp.mpr key
    _ = x ^ K₂ := by rw [Real.exp_nat_mul, Real.exp_log hx0]

/-- A threshold grows when the absolute constant grows or the scale shrinks. -/
theorem big_le_big {K K' : ℕ} {s s' : ℝ} (hK : 1 ≤ K) (hKK : K ≤ K') (hs' : 0 < s')
    (hss : s' ≤ s) (hs : s ≤ 1) : big K s ≤ big K' s' := by
  unfold big
  apply Real.exp_le_exp.mpr
  have hs0 : 0 < s := hs'.trans_le hss
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKK' : (K : ℝ) ≤ K' := by exact_mod_cast hKK
  have h1 : 1 ≤ (K : ℝ) / s := by rw [le_div_iff₀ hs0]; linarith
  have h2 : (K : ℝ) / s ≤ K' / s' :=
    div_le_div₀ (by linarith) hKK' hs' hss
  calc ((K : ℝ) / s) ^ K ≤ ((K' : ℝ) / s') ^ K := pow_le_pow_left₀ (by linarith) h2 K
    _ ≤ ((K' : ℝ) / s') ^ K' := pow_le_pow_right₀ (h1.trans h2) hKK

theorem huge_mono {c c' ε : ℝ} (hε : 0 < ε) (h : c ≤ c') : huge c ε ≤ huge c' ε := by
  unfold huge
  gcongr

/-- The threshold of a descent loss is doubly exponential in `1/ζ`. -/
theorem big_expo_le_huge (K K' : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → big K (expo K' ζ) ≤ huge c ζ := by
  refine ⟨(K : ℝ) ^ 2 + K * K' + 1, by positivity, fun ζ hζ hζ1 => ?_⟩
  unfold big huge expo
  apply Real.exp_le_exp.mpr
  have h1 : (K : ℝ) / Real.exp (-((K' : ℝ) / ζ)) = K * Real.exp (K' / ζ) := by
    rw [Real.exp_neg, div_inv_eq_mul]
  have h2 : (K : ℝ) ^ K ≤ Real.exp ((K : ℝ) ^ 2) := by
    calc (K : ℝ) ^ K ≤ (Real.exp K) ^ K :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (K : ℝ)]) K
      _ = Real.exp ((K : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf
  rw [h1, mul_pow, ← Real.exp_nat_mul]
  have h3 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 / ζ := le_div_self (by positivity) hζ hζ1
  have h4 : 0 ≤ 1 / ζ := by positivity
  calc (K : ℝ) ^ K * Real.exp (K * (K' / ζ)) ≤
        Real.exp ((K : ℝ) ^ 2) * Real.exp (K * (K' / ζ)) := by gcongr
    _ = Real.exp ((K : ℝ) ^ 2 + K * (K' / ζ)) := by rw [Real.exp_add]
    _ ≤ Real.exp (((K : ℝ) ^ 2 + K * K' + 1) / ζ) := by
        apply Real.exp_le_exp.mpr
        rw [add_div, add_div, mul_div_assoc]
        linarith

/-- Above `big K (β / L)` the power `n^β` exceeds `L`. -/
theorem le_rpow_of_big {K : ℕ} (hK : 2 ≤ K) {β L : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hL : 1 ≤ L) {n : ℕ} (hn : big K (β / L) ≤ n) : L ≤ (n : ℝ) ^ β := by
  unfold big at hn
  have hL0 : 0 < L := by linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hy : ((K : ℝ) / (β / L)) ^ K ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hn
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbl : β / L ≤ 1 := (div_le_one hL0).mpr (hβ1.trans hL)
  have hbase : 2 ≤ (K : ℝ) / (β / L) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hsq : ((K : ℝ) / (β / L)) ^ 2 ≤ ((K : ℝ) / (β / L)) ^ K :=
    pow_le_pow_right₀ (by linarith) hK
  -- β log n ≥ β (K L / β)^2 ≥ L ≥ log L
  have h1 : L ≤ β * Real.log n := by
    have e : (K : ℝ) / (β / L) = K * L / β := by field_simp
    rw [e] at hsq
    have h2 : β * ((K : ℝ) * L / β) ^ 2 = K ^ 2 * L ^ 2 / β := by field_simp
    have h3 : L ≤ (K : ℝ) ^ 2 * L ^ 2 / β := by
      rw [le_div_iff₀ hβ]
      nlinarith [mul_le_mul hK2 hK2 (by norm_num) (by linarith : (0:ℝ) ≤ K)]
    calc L ≤ (K : ℝ) ^ 2 * L ^ 2 / β := h3
      _ = β * ((K : ℝ) * L / β) ^ 2 := h2.symm
      _ ≤ β * Real.log n := by
          apply mul_le_mul_of_nonneg_left _ hβ.le
          exact hsq.trans (by rw [e] at hy; exact hy)
  have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  calc L = Real.exp (Real.log L) := (Real.exp_log hL0).symm
    _ ≤ Real.exp (β * Real.log n) := Real.exp_le_exp.mpr (hlogL.trans h1)
    _ = (n : ℝ) ^ β := by rw [Real.rpow_def_of_pos hnpos, mul_comm]

/-- Above `big K (β / M)` the logarithm `M log n` is below `n^β`. -/
theorem log_lt_rpow_of_big {K : ℕ} (hK : 2 ≤ K) {β M : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hM : 1 ≤ M) {n : ℕ} (hn : big K (β / M) ≤ n) : M * Real.log n < (n : ℝ) ^ β := by
  unfold big at hn
  have hM0 : 0 < M := by linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hy : ((K : ℝ) / (β / M)) ^ K ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hn
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have e : (K : ℝ) / (β / M) = K * M / β := by field_simp
  rw [e] at hy
  have hbase : 1 ≤ (K : ℝ) * M / β := by
    rw [le_div_iff₀ hβ]; nlinarith
  have hsq : ((K : ℝ) * M / β) ^ 2 ≤ ((K : ℝ) * M / β) ^ K := pow_le_pow_right₀ hbase hK
  set y := Real.log n
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  -- y ≥ 4 M^2 / β^2 > 2 M / β^2
  have hy2 : 4 * M ^ 2 / β ^ 2 ≤ y := by
    have : ((K : ℝ) * M / β) ^ 2 = K ^ 2 * M ^ 2 / β ^ 2 := by field_simp
    have h4 : 4 * M ^ 2 / β ^ 2 ≤ (K : ℝ) ^ 2 * M ^ 2 / β ^ 2 := by
      gcongr; nlinarith
    linarith
  have hlt : 2 * M < β ^ 2 * y := by
    have := (div_le_iff₀ (by positivity : (0:ℝ) < β ^ 2)).mp hy2
    nlinarith
  have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ β * y)
  have hpos : 0 < y := lt_of_lt_of_le (by positivity) hy2
  calc M * y < (β * y) ^ 2 / 2 := by nlinarith
    _ ≤ 1 + β * y + (β * y) ^ 2 / 2 := by nlinarith
    _ ≤ Real.exp (β * y) := hq
    _ = (n : ℝ) ^ β := by rw [Real.rpow_def_of_pos hnpos, mul_comm]

/-- Dividing the scale by `m` costs a factor `m` in the absolute constant. -/
theorem big_div_le {K m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    big K (s / m) ≤ big (m * K) s := by
  unfold big
  apply Real.exp_le_exp.mpr
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have e : (K : ℝ) / (s / m) = ((m * K : ℕ) : ℝ) / s := by push_cast; field_simp
  rw [e]
  have h1 : 1 ≤ ((m * K : ℕ) : ℝ) / s := by
    rw [le_div_iff₀ hs]; push_cast; nlinarith
  exact pow_le_pow_right₀ h1 (Nat.le_mul_of_pos_left K (by omega))

end Cerny.Effective

end
