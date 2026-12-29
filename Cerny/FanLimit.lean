module

public import Cerny.FanPoly
public import Cerny.PhaseSetup
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Case B, Part 5. Uniform power-sized fans

A single positive exponent ξ is chosen before the number of states,
the alphabet, the ordered pair and the automaton. The proof only uses
the prescribed positive lower bounds on density and congruence size.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Cerny.Fan

universe u

variable {ξ τ β α : ℝ} {n k r : ℕ}

/-- Fan size used for all pairs, rounded upward. -/
def size (n : ℕ) (ξ : ℝ) : ℕ := ⌈(n : ℝ) ^ ξ⌉₊

theorem size_lower (n : ℕ) (ξ : ℝ) : (n : ℝ) ^ ξ ≤ size n ξ := Nat.le_ceil _

/-- B5.2.12. A small power of the number of states suffices to
dominate the number of required multiplicative star steps. -/
theorem eventually_growth (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) < (9 / 8 : ℝ) ^ size n ξ := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 9 / 8)
  have hlim : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ ξ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hξ).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds hp)] with n hn h
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply (Real.log_lt_log_iff hn' (by positivity)).mp
  rw [Real.log_pow]
  have h₁ := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) ^ ξ)).mp h
  rw [mul_comm] at h₁
  exact h₁.trans_le (mul_le_mul_of_nonneg_right (size_lower _ _) hp.le)

/-- B5.2.13. The polynomial multiplier fits any prescribed positive
power budget by reducing the fan exponent once. -/
theorem eventually_cost (r : ℕ) (hτ : 0 < τ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ τ ∧
      ∀ᶠ n : ℕ in atTop, cost r (size n ξ) * n ≤ ⌊(n : ℝ) ^ (1 + τ)⌋₊ := by
  obtain ⟨k, hk⟩ := Growth.cost_bound r
  let ξ := τ / (2 * (k + 1 : ℝ))
  have hξ : 0 < ξ := by unfold ξ; positivity
  have he : (ξ + ξ) * k ≤ τ := by
    have he' : ξ * (2 * (k + 1 : ℝ)) = τ := div_mul_cancel₀ _ (by positivity)
    linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)^ξ) atTop atTop :=
    (tendsto_rpow_atTop hξ).comp tendsto_natCast_atTop_atTop
  refine ⟨ξ, hξ, div_le_self hτ.le (by linarith [Nat.cast_nonneg (α := ℝ) k]), ?_⟩
  filter_upwards [hlim.eventually (eventually_ge_atTop 2), eventually_gt_atTop 0]
    with n hb hn
  have hn' := (Nat.cast_pos.mpr hn : 0 < (n : ℝ))
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 2 ≤ size n ξ := by
    have h₀ := hb.trans (size_lower n ξ)
    exact_mod_cast h₀
  have hsize : (size n ξ : ℝ) ≤ (n : ℝ) ^ (ξ + ξ) := by
    rw [Real.rpow_add hn']
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ)^ξ)).le.trans (by nlinarith)
  have hbound : (cost r (size n ξ) : ℝ) ≤ (n : ℝ)^τ := by
    refine (Nat.cast_le.mpr (hk _ hs)).trans ?_
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hsize k).trans ?_
    rw [← Real.rpow_mul_natCast hn'.le]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ he
  apply Nat.le_floor
  rw [Nat.cast_mul, Real.rpow_add hn', Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left hbound hn'.le

theorem exists_reciprocal (hα : 0 < α) :
    ∃ r : ℕ, 0 < r ∧ ∀ n h : ℕ, α * n ≤ (h : ℝ) → n ≤ h * r := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / α)
  have h₀ : (0 : ℝ) < r := lt_trans (by positivity) hr
  refine ⟨r, Nat.cast_pos.mp h₀, ?_⟩
  intro n h hd
  have ht := (div_lt_iff₀ hα).mp hr
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right hd h₀.le]

theorem longer {σ ι : Type*} {A : DFA ι σ} {x y : σ} {R : Finset σ} {s L T : ℕ}
    (h : A.FanAt x y R s L) (ht : L ≤ T) : A.FanAt x y R s T := by
  obtain ⟨z, v, hl, hx, hy, hi⟩ := h
  exact ⟨z, v, fun i => (hl i).trans ht, hx, hy, hi⟩

/-- B5.2.14. The all-pair power version, including all large targets R,
with no change of exponent at a later pair or target. -/
theorem eventually_fans (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) :
    ∃ r : ℕ, ∃ ξ : ℝ, 0 < r ∧ 0 < ξ ∧ ξ ≤ τ ∧
      ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) (A : DFA ι (Fin n)) (R : Finset (Fin n)),
        A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
        α * n ≤ (R.card : ℝ) → A.Protected R ⌊(n : ℝ) ^ (1 + τ)⌋₊ →
        n ≤ R.card * r ∧
        ∀ x y, x ≠ y → A.FanAt x y R (size n ξ) ⌊(n : ℝ) ^ (1 + τ)⌋₊ := by
  obtain ⟨r, hr, hd⟩ := exists_reciprocal hα
  obtain ⟨ξ, hξ, he, hcost⟩ := eventually_cost r hτ
  refine ⟨r, ξ, hr, hξ, he, ?_⟩
  filter_upwards [hcost, eventually_growth hξ, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((cut r : ℝ) / β))] with n hl hs hk
  intro ι A R hconn hsync hc hR hp
  have hdense := hd _ _ hR
  have ht : (cut r : ℝ) < β * n := (div_lt_iff₀' hβ).mp hk
  refine ⟨hdense, ?_⟩
  intro x y hne
  have hlen : cost r (size n ξ) * Fintype.card (Fin n) ≤ ⌊(n : ℝ) ^ (1 + τ)⌋₊ :=
    by simpa using hl
  exact longer (fan_polynomial hconn hsync hc hr (by simpa using hdense)
    (by simpa using ht) (by simpa using hs) (hp.mono hlen) hne) hlen

end Cerny.Fan
