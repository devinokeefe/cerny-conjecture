module

public import Cerny.SelectorPhaseScale
public import Cerny.SelectorSelect

/-!
# Case B, Parts 3 and 4. All asymptotic inputs of the selector argument

The lower cutoff θmin is chosen before η. The automaton comes after
the size threshold. A single θ then governs both compression words,
the scale bounds and the separating menus.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Phase.Scales

universe u

theorem eventually_selector (δα β : ℝ) (ha : 0 < δα) (hb : 0 < β) :
    ∃ θmin η₀ : ℝ, 0 < θmin ∧ 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)) (P : ℝ) (w : List ι),
        A.PhaseInput δα β η P w →
        ∃ θ : ℝ, θmin ≤ θ ∧ θ < 1 / 100000 ∧
          Sizes n ((n : ℝ) ^ (θ / 200)) ((n : ℝ) ^ (θ / 8)) ∧
          P ≤ (n : ℝ) ^ (θ / 200) ∧
          1 + P / (n : ℝ) ^ 2 * w.length ≤ (n : ℝ) ^ (θ / 200) ∧
          (n : ℝ) ≤ (n : ℝ) ^ (θ / 200) * A.rank w ∧
          ∃ _ : A.PrivateSelector β θ, ∃ d c : List ι,
            A.CompressionWord (A.fullImage w) θ 32 d ∧
            A.CompressionWord (A.fullImage w) θ 180 c := by
  obtain ⟨θmin, ε, ht, he, hall⟩ := Selector.exists_uniform_selector.{u} ha hb
  refine ⟨θmin, min ε (θmin / 200), ht, by positivity, ?_⟩
  intro η hη hη'
  obtain ⟨n₀, hn₀⟩ := hall η hη (le_min_iff.mp hη').1
  filter_upwards [eventually_ge_atTop n₀, eventually_selector_sizes ha ht,
    DFA.eventually_compression_word.{u} ha ht] with n hn hs hc
  intro ι _ A P w h
  obtain ⟨θ, hθ, hθ', ⟨S⟩⟩ := hn₀ n hn ι A P w h
  obtain ⟨hsize, hden⟩ := hs θ hθ hθ'.le
  have hpow := Real.rpow_le_rpow_of_exponent_le hsize.n1
    (show η ≤ θ / 200 by linarith only [hθ, (le_min_iff.mp hη').2])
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

end Cerny.Phase.Scales
