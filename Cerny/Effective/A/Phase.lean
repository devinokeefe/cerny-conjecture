module

public import Cerny.Effective.A.Arith
public import Cerny.Effective.Vendor.A.PhaseBound
public import Cerny.Effective.Vendor.A.SelectorScale

/-!
# The phase half of Case B with explicit constants

`phase_bound_at` is `Cerny.Effective.phase_bound_explicit` with `K = 72`. It applies
`Cerny.Effective.phaseBound_at`, the single-size copy of `Cerny.phaseBound`, and checks its size
conditions from `big 72 η ≤ n`.

The lower cutoff is O'Keefe's `selectorMin α = 1 / (200000 · 4096 ^ ⌈1/α⌉)`, which is at
least `expo 42 α`.
-/

@[expose] public section

namespace Cerny.Effective

open Cerny Cerny.Effective.Selector

universe u

/-- The selector cutoff is at least the descent loss `exp (-42/α)`. -/
theorem expo_le_selectorMin {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    expo 42 α ≤ selectorMin α := by
  unfold selectorMin expo
  set k := ⌈1 / α⌉₊ with hk
  have hk1 : (k : ℝ) < 1 / α + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4096 : (4096 : ℝ) ^ k ≤ Real.exp (12 * k) := by
    have := two_pow_le_exp (12 * k)
    rw [pow_mul] at this; push_cast at this; norm_num at this; exact this
  have h2e5 : (200000 : ℝ) ≤ Real.exp 18 := by
    have := two_pow_le_exp 18; push_cast at this; linarith
  have hpos : (0 : ℝ) < 200000 * 4096 ^ k := by positivity
  rw [div_div, le_div_iff₀ hpos]
  calc Real.exp (-(((42 : ℕ) : ℝ) / α)) * (200000 * 4096 ^ k)
      ≤ Real.exp (-(((42 : ℕ) : ℝ) / α)) * (Real.exp 18 * Real.exp (12 * k)) := by
        gcongr
    _ = Real.exp (18 + 12 * k - 42 / α) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ Real.exp 0 := by
        apply Real.exp_le_exp.mpr
        have h1 : 1 ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith
        have e42 : (42 : ℝ) / α = 42 * (1 / α) := by ring
        rw [e42]; linarith
    _ = 1 := Real.exp_zero

/-- The descent loss with `K = 72` is below the scale `selectorMin α · α β / (4·10^8)`, which
controls every size condition of the phase half. -/
theorem expo72_le {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) :
    expo 72 α * expo 72 β ≤ selectorMin α * α * β / 400000000 := by
  have e : expo 72 α = expo 42 α * (expo 1 α * expo 29 α) := by
    rw [expo_mul, expo_mul]
  have h1 := expo_le_selectorMin hα hα1
  have h2 : expo 1 α ≤ α := expo_le_self le_rfl hα
  have h3 : expo 29 α ≤ 1 / 400000000 := by
    have h29 : (400000000 : ℝ) ≤ Real.exp 29 := by
      have := two_pow_le_exp 29; push_cast at this; linarith
    refine (expo_le_exp_neg (K := 29) hα hα1).trans ?_
    rw [Real.exp_neg, ← one_div]; push_cast
    exact one_div_le_one_div_of_le (by norm_num) h29
  have h4 : expo 72 β ≤ β := expo_le_self (by norm_num) hβ
  have p1 := expo_pos 42 α; have p2 := expo_pos 1 α; have p3 := expo_pos 29 α
  have p4 := expo_pos 72 β
  have p5 := selectorMin_pos α
  rw [e]
  calc expo 42 α * (expo 1 α * expo 29 α) * expo 72 β
      ≤ selectorMin α * (α * (1 / 400000000)) * β := by gcongr
    _ = selectorMin α * α * β / 400000000 := by ring

/-- The size conditions of `Cerny.Effective.phaseBound_at` and `Cerny.Effective.Local.local_phase_at`
at one size `n`, with `a = selectorMin α`. -/
structure SelectorSizes (α β : ℝ) (n : ℕ) : Prop where
  n1 : 1 < n
  h₀ : 8 ≤ (n : ℝ) ^ selectorMin α
  h₁ : 32 / α < (n : ℝ) ^ selectorMin α
  h₂ : 4 / (α * β) < (n : ℝ) ^ selectorMin α
  hD : ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ (selectorMin α / 200)
  hx : 1000000 ≤ (n : ℝ) ^ (selectorMin α / 200)
  hy : 1 / α ≤ (n : ℝ) ^ (selectorMin α / 200)
  hD' : ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ (selectorMin α / 40)
  h₂' : 2 ≤ (n : ℝ) ^ (selectorMin α / 40)
  h₈ : 8 / α ≤ (n : ℝ) ^ (selectorMin α / 40)
  /-- The allowed price exponents. -/
  room : ∀ η : ℝ, η ≤ selectorMin α * α * β / 400000000 → η ≤ selectorMin α / 200

/-- All size conditions of the phase half follow from `big K η ≤ n` once
`η ≤ selectorMin α · α β / (4·10^8)`. -/
theorem selectorSizes_of_big {K : ℕ} (hK : 2 ≤ K) {α β η : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hη : 0 < η) (hkey : η ≤ selectorMin α * α * β / 400000000)
    {n : ℕ} (hn : big K η ≤ n) : SelectorSizes α β n := by
  set a := selectorMin α with ha_def
  have ha0 : 0 < a := selectorMin_pos α
  have ha1 : a ≤ 1 / 200000 := by
    rw [ha_def]; unfold selectorMin
    exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hαβ : 0 < α * β := mul_pos hα hβ
  have hαβ1 : α * β ≤ 1 := by nlinarith
  -- every size condition is `m / (α β) ≤ n ^ (a / c)` with `c m ≤ 4·10^8`
  have pw : ∀ c m : ℝ, 1 ≤ c → 1 ≤ m → c * m ≤ 400000000 →
      m / (α * β) ≤ (n : ℝ) ^ (a / c) := by
    intro c m hc hm hcm
    apply le_rpow_of_big_le hK hη (by positivity)
      ((div_le_self ha0.le hc).trans (by linarith)) ((one_le_div hαβ).mpr (by linarith)) _ hn
    calc η ≤ a * α * β / 400000000 := hkey
      _ ≤ a * α * β / (c * m) := by gcongr
      _ = a / c / (m / (α * β)) := by field_simp
  have pw' : ∀ c m : ℝ, 1 ≤ c → 1 ≤ m → c * m ≤ 400000000 → m ≤ (n : ℝ) ^ (a / c) := by
    intro c m hc hm hcm
    exact (le_div_self (by linarith) hαβ hαβ1).trans (pw c m hc hm hcm)
  have hα' : ∀ m : ℝ, 0 ≤ m → m / α ≤ m / (α * β) := fun m hm =>
    div_le_div_of_nonneg_left hm hαβ (by nlinarith)
  have hlog : ∀ c : ℝ, 1 ≤ c → c ≤ 400 → 6 * Real.log n < (n : ℝ) ^ (a / c) := by
    intro c hc hc4
    apply log_lt_rpow_of_big_le hK hη (by positivity)
      ((div_le_self ha0.le hc).trans (by linarith)) (by norm_num) _ hn
    have : a * α * β / 400000000 ≤ a / c / 6 := by
      rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      have : a * α * β ≤ a := by nlinarith
      nlinarith
    linarith
  have hn3 : (3 : ℝ) ≤ n := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) ^ a := by simpa using pw' 1 3 le_rfl (by norm_num) (by norm_num)
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.cast_zero, Real.zero_rpow ha0.ne'] at h3; norm_num at h3
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
      have := Real.rpow_le_rpow_of_exponent_le h1 (show a ≤ 1 by linarith)
      rw [Real.rpow_one] at this; linarith
  have hn3' : 3 ≤ n := by exact_mod_cast hn3
  have hn1 : 1 < n := by omega
  have hdiv : ∀ c : ℝ, a / c / 2 = a / (2 * c) := fun c => by ring
  have stages : ∀ c : ℝ, 1 ≤ c → c ≤ 200 →
      ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ (a / c) := by
    intro c hc hc2
    apply Cerny.Effective.Selector.compression_stages_at _ _ (by omega)
    · rw [hdiv]; exact exists_double_index hn3' (hlog (2 * c) (by linarith) (by linarith))
    · rw [hdiv]; exact pw' (2 * c) 2 (by linarith) (by norm_num) (by nlinarith)
  have h₀ : 8 ≤ (n : ℝ) ^ a := by simpa using pw' 1 8 le_rfl (by norm_num) (by norm_num)
  have h₁ : 32 / α < (n : ℝ) ^ a := by
    have := pw 1 33 le_rfl (by norm_num) (by norm_num); rw [div_one] at this
    have := hα' 33 (by norm_num)
    have : 32 / α < 33 / α := div_lt_div_of_pos_right (by norm_num) hα
    linarith
  have h₂ : 4 / (α * β) < (n : ℝ) ^ a := by
    have := pw 1 5 le_rfl (by norm_num) (by norm_num); rw [div_one] at this
    have : 4 / (α * β) < 5 / (α * β) := div_lt_div_of_pos_right (by norm_num) hαβ
    linarith
  have hx : 1000000 ≤ (n : ℝ) ^ (a / 200) := pw' 200 1000000 (by norm_num) (by norm_num) (by norm_num)
  have hy : 1 / α ≤ (n : ℝ) ^ (a / 200) :=
    (hα' 1 (by norm_num)).trans (pw 200 1 (by norm_num) le_rfl (by norm_num))
  have h₂' : 2 ≤ (n : ℝ) ^ (a / 40) := pw' 40 2 (by norm_num) (by norm_num) (by norm_num)
  have h₈ : 8 / α ≤ (n : ℝ) ^ (a / 40) :=
    (hα' 8 (by norm_num)).trans (pw 40 8 (by norm_num) (by norm_num) (by norm_num))
  have hroom : a * α * β / 400000000 ≤ a / 200 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have : a * α * β ≤ a := by nlinarith
    nlinarith
  exact ⟨hn1, h₀, h₁, h₂, stages 200 (by norm_num) le_rfl, hx, hy,
    stages 40 (by norm_num) (by norm_num), h₂', h₈, fun η' hη'' => hη''.trans hroom⟩

theorem phase_bound_at :
    ∀ α β : ℝ, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 →
      ∀ η : ℝ, 0 < η → η ≤ expo 72 α * expo 72 β →
        ∀ n : ℕ, big 72 η ≤ n → ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P : ℝ)
          (w : List ι), A.PhaseInput α β η P w →
            ∃ θ, expo 72 α * expo 72 β ≤ θ ∧ θ < 1 / 100000 ∧ A.LowGrowthAt θ := by
  intro α β hα hα1 hβ hβ1 η hη hηle n hn ι _ A P w hin
  have hkey : η ≤ selectorMin α * α * β / 400000000 := hηle.trans (expo72_le hα hα1 hβ)
  have S := selectorSizes_of_big (K := 72) (by norm_num) hα hα1 hβ hβ1 hη hkey hn
  obtain ⟨θ, hθ, hθ', hg⟩ := Cerny.Effective.phaseBound_at.{u} hα hβ hη (S.room η hkey) S.n1 S.h₀
    S.h₁ S.h₂ S.hD S.hx S.hy S.hD' S.h₂' S.h₈ ι A P w hin
  refine ⟨θ, le_trans ?_ hθ, hθ', hg⟩
  calc expo 72 α * expo 72 β ≤ expo 72 α * 1 :=
        mul_le_mul_of_nonneg_left (expo_le_one hβ) (expo_pos _ _).le
    _ = expo 72 α := mul_one _
    _ ≤ expo 42 α := expo_anti (by norm_num) hα
    _ ≤ selectorMin α := expo_le_selectorMin hα hα1

end Cerny.Effective
