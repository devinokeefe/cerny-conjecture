module

public import Cerny.SelectorReady
public import Cerny.Effective.Vendor.A.Selector
public import Cerny.Effective.Vendor.A.SelectorPhaseScale
public import Cerny.Effective.Vendor.A.SelectorWord

/-!
# Case B, Parts 3 and 4. All asymptotic inputs of the selector argument

Modified copy of `Cerny/SelectorReady.lean`: `eventually_selector` becomes `selector_ready_at`.
The lower cutoff is `θmin = selectorMin δα`, the price exponent is any
`η ≤ selectorMin δα / 200`, and the `filter_upwards` inputs become the size conditions of
`uniform_selector_at`, `selector_sizes_at` and `compression_word_at`.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Phase.Scales

open Cerny Cerny.Phase.Scales Cerny.Effective.Selector

universe u

theorem selector_ready_at {δα β η : ℝ} (ha : 0 < δα) (hb : 0 < β) (hη : 0 < η)
    (hη' : η ≤ selectorMin δα / 200) {n : ℕ} (hn : 1 < n)
    (h₀ : 8 ≤ (n : ℝ) ^ selectorMin δα) (h₁ : 32 / δα < (n : ℝ) ^ selectorMin δα)
    (h₂ : 4 / (δα * β) < (n : ℝ) ^ selectorMin δα)
    (hD : ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ (selectorMin δα / 200))
    (hx : 1000000 ≤ (n : ℝ) ^ (selectorMin δα / 200))
    (hy : 1 / δα ≤ (n : ℝ) ^ (selectorMin δα / 200))
    (hD' : ∃ D : ℕ, 1 ≤ D ∧ n < 2 ^ D ∧ (D : ℝ) ≤ (n : ℝ) ^ (selectorMin δα / 40))
    (h₂' : 2 ≤ (n : ℝ) ^ (selectorMin δα / 40)) (h₈ : 8 / δα ≤ (n : ℝ) ^ (selectorMin δα / 40)) :
    ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P : ℝ) (w : List ι),
        A.PhaseInput δα β η P w →
        ∃ θ : ℝ, selectorMin δα ≤ θ ∧ θ < 1 / 100000 ∧
          Sizes n ((n : ℝ) ^ (θ / 200)) ((n : ℝ) ^ (θ / 8)) ∧
          P ≤ (n : ℝ) ^ (θ / 200) ∧
          1 + P / (n : ℝ) ^ 2 * w.length ≤ (n : ℝ) ^ (θ / 200) ∧
          (n : ℝ) ≤ (n : ℝ) ^ (θ / 200) * A.rank w ∧
          ∃ _ : A.PrivateSelector β θ, ∃ d c : List ι,
            A.CompressionWord (A.fullImage w) θ 32 d ∧
            A.CompressionWord (A.fullImage w) θ 180 c := by
  have ht := selectorMin_pos δα
  have hη2 : η ≤ selectorMin δα / 2 := hη'.trans (by linarith)
  have hs := selector_sizes_at ha hD hn.le hx hy
  have hc := Cerny.Effective.DFA.compression_word_at.{u} ha ht hD' hn.le h₂' h₈
  intro ι _ A P w h
  obtain ⟨θ, hθ, hθ', ⟨S⟩⟩ := uniform_selector_at.{u} ha hb hη2 hn h₀ h₁ h₂ ι A P w h
  obtain ⟨hsize, hden⟩ := hs θ hθ hθ'.le
  have hpow := Real.rpow_le_rpow_of_exponent_le hsize.n1
    (show η ≤ θ / 200 by linarith only [hθ, hη'])
  have hcost := h.cost_le.trans hpow
  rw [← div_mul_eq_mul_div] at hcost
  have hc' := hc ι A (A.fullImage w) h.strong h.dense
  obtain ⟨d, hd⟩ := hc' θ 32 hθ hθ'.le (by norm_num) (by norm_num)
  obtain ⟨c, hd'⟩ := hc' θ 180 hθ hθ'.le (by norm_num) le_rfl
  refine ⟨θ, hθ, hθ', hsize, h.price_le.trans hpow, hcost, ?_, S, d, c, hd, hd'⟩
  calc
    _ ≤ (n : ℝ) ^ (θ / 200) * δα * n := le_mul_of_one_le_left hsize.npos.le hden
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h.dense (by positivity)

end Cerny.Effective.Phase.Scales
