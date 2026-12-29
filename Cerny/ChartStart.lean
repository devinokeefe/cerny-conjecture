module

public import Cerny.ChartWindow

/-!
# Case B, Parts 6.1 and 6.3. Obtaining the stable image

The same phase input and growth bound give insertion, mixing and a
single stable image. The letters, automaton, price, minimizing word and
growth exponent are all quantified after the exponent d of the saving.
This statement precedes the integer count and exact multiplicity cap.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Chart

universe u

def mapBudget (n : ℕ) (θ : ℝ) : ℕ := powerBudget n (2 - 20 * θ)
def insertionBudget (n : ℕ) (θ : ℝ) : ℕ := powerBudget n (1 + θ / 16)
def mixerBudget (n : ℕ) (θ : ℝ) : ℕ := powerBudget n (2 - 20 * θ + 2 * (θ / 16))
def protectionBudget (n : ℕ) (θmin : ℝ) : ℕ := powerBudget n (2 - 18 * θmin)

variable {δ θmin : ℝ}

theorem eventually_phase_image (hδ : 0 < δ) (hmin : 0 < θmin) (ht : θmin ≤ 1 / 100000) :
    ∃ d : ℝ, 0 < d ∧ d ≤ θmin ∧
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type u) (A : DFA α (Fin n)) (β η P : ℝ) (w : List α),
      η ≤ θmin → A.PhaseInput δ β η P w →
      ∀ θ : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
      WholeInsertion A (mapBudget n θ) (insertionBudget n θ) ((n : ℝ) ^ (-(θ / 16))) ∧
      HasMixer A (mixerBudget n θ) ((n : ℝ) ^ (-12 : ℝ)) ∧
      A.Protected (A.fullImage w) (protectionBudget n θmin) ∧
      Nonempty (StableImage A (A.fullImage w) (mixerBudget n θ)
        (protectionBudget n θmin) ((n : ℝ) ^ d)) := by
  obtain ⟨d, hd, hd', hst⟩ := eventually_stable_image.{u} hδ hmin ht
  refine ⟨d, hd, hd', ?_⟩
  filter_upwards [hst, eventually_phase_laws.{u} hδ hmin, eventually_gt_atTop 1]
    with n hs hl hn
  intro α A β η P w hη h θ hθ hθ' hg
  obtain ⟨hi, hm⟩ := hl α A β η P w hη h θ hθ hθ' hg
  have hp := zero_le_one.trans h.one_le
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hcost := Selector.initial_cost (a := 18 * θmin) hn'
    (by linarith only [hη, hmin]) hp h.price_le
  have hprotect := h.opt.protected_image (div_nonneg hp (sq_nonneg _)) hcost
  have htime : mixerBudget n θ ≤ powerBudget n (2 - 19 * θmin) := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le hn'.le (by linarith only [hmin, hθ])
  exact ⟨hi, hm, hprotect, hs α A _ _ h.strong h.dense hprotect htime hm⟩

end Cerny.Chart
