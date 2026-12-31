module

public import Cerny.LocalPhase
public import Cerny.Effective.Vendor.A.Selector
public import Cerny.Effective.Vendor.A.SelectorPhaseScale
public import Cerny.Effective.Vendor.A.SelectorWord

/-!
# Part 9. Low growth from the local comparisons

Modified copy of `Cerny/LocalPhase.lean`: `phase` (the statement `Phase`) becomes
`local_phase_at`, at one size `n`. The cutoff is `θmin = selectorMin δ`, the price exponents
are `η ≤ selectorMin δ / 200`, and the inputs of `filter_upwards` (`local_at`,
`selector_sizes_at`, `compression_word_at`, `1 < n`) become their size conditions.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Local

open Cerny Cerny.Local Cerny.Phase.Scales Cerny.Effective.Selector Cerny.Effective.Phase.Scales

universe u

theorem local_phase_at {δ β η : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hη : η ≤ selectorMin δ / 200)
    {n : ℕ} (hn : 1 < n)
    (h₀ : 8 ≤ (n : ℝ) ^ selectorMin δ) (h₁ : 32 / δ < (n : ℝ) ^ selectorMin δ)
    (h₂ : 4 / (δ * β) < (n : ℝ) ^ selectorMin δ)
    (hD : ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ (selectorMin δ / 200))
    (hx : 1000000 ≤ (n : ℝ) ^ (selectorMin δ / 200))
    (hy : 1 / δ ≤ (n : ℝ) ^ (selectorMin δ / 200))
    (hD' : ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ (selectorMin δ / 40))
    (h₂' : 2 ≤ (n : ℝ) ^ (selectorMin δ / 40)) (h₈ : 8 / δ ≤ (n : ℝ) ^ (selectorMin δ / 40)) :
    ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P U : ℝ) (w : List ι),
      A.LocalInput δ β η P U w →
      ∃ θ : ℝ, selectorMin δ ≤ θ ∧ θ < 1 / 100000 ∧ A.LowGrowthAt θ := by
  let k := ⌈1 / δ⌉₊
  let t := (4096 : ℝ) ^ k
  have ht : 0 < t := by unfold t; positivity
  let a := 1 / 200000 / t
  have ha : 0 < a := by unfold a; positivity
  have hmax : (4096 : ℝ) ^ ⌈1 / δ⌉₊ * a < 1 / 100000 := by
    change t * (1 / 200000 / t) < _
    rw [mul_div_cancel₀ _ ht.ne']
    norm_num
  have hsel := local_at.{u} hδ hβ ha hmax hn h₀ h₁ h₂
  have hs := selector_sizes_at hδ hD hn.le hx hy
  have hc := Cerny.Effective.DFA.compression_word_at.{u} hδ ha hD' hn.le h₂' h₈
  intro ι _ A P U w h
  have hη' : η < a := by
    have : η ≤ a / 200 := hη
    linarith only [ha, this]
  have hp := zero_le_one.trans h.one_le
  have hcost := Selector.initial_cost (n := n) (by exact_mod_cast hn) hη' hp h.price_le
  obtain ⟨j, hj, ⟨S⟩⟩ := hsel ι A P η w h.strong h.sync h.classes h.dense hη' hp h.price_le
    (h.short hcost)
  let θ := (4096 : ℝ) ^ j * a
  have hθ : a ≤ θ := le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))
  have hθ' : θ < 1 / 100000 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1 : ℝ) ≤ 4096) hj.le) ha.le).trans_lt hmax
  obtain ⟨z, hden⟩ := hs θ hθ hθ'.le
  have hpow := Real.rpow_le_rpow_of_exponent_le z.n1
    (show η ≤ θ / 200 by
      have : η ≤ a / 200 := hη
      linarith only [hθ, this])
  have hc' := hc ι A (A.fullImage w) h.strong h.dense
  obtain ⟨d, hd⟩ := hc' θ 32 hθ hθ'.le (by norm_num) (by norm_num)
  obtain ⟨c, hd'⟩ := hc' θ 180 hθ hθ'.le (by norm_num) le_rfl
  have hr : (n : ℝ) ≤ (n : ℝ) ^ (θ / 200) * A.rank w := by
    apply (le_mul_of_one_le_left z.npos.le hden).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.dense (by positivity)
  have hp' := h.price_le.trans hpow
  refine ⟨θ, hθ, hθ', z.local_growth rfl rfl (ha.le.trans hθ) h.one_le hp'
    (h.initial_budget.trans hpow) hr S h.strong h.sync hd hd' ?_⟩
  intro v hv
  simpa only [DFA.rank, DFA.fullImage_append] using h.loss_at (z.price_small hp hp') v hv

end Cerny.Effective.Local
