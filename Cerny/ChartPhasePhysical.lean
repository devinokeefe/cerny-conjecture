module

public import Cerny.ChartFinite
public import Cerny.ChartLimit

/-!
# Case B, Parts 6.1 and 6.3. The physical chart at a low-growth phase

The chart can be constructed for any fixed law W with the stated
length and mixing bounds. In particular W can be the sparse mixer
chosen separately in Part 6.2.
-/

@[expose] public section

noncomputable section

open Filter

namespace Cerny.Chart

universe u v

variable {δ θmin : ℝ}

theorem eventually_physical (hδ : 0 < δ) (hmin : 0 < θmin) (ht : θmin ≤ 1 / 100000) :
    ∃ e : ℝ, 0 < e ∧ e ≤ θmin ∧
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type u) (A : DFA α (Fin n)) (β η P : ℝ) (w : List α),
      η ≤ θmin → A.PhaseInput δ β η P w →
      ∀ θ : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
      WholeInsertion A (mapBudget n θ) (insertionBudget n θ) ((n : ℝ) ^ (-(θ / 16))) ∧
      HasMixer A (mixerBudget n θ) ((n : ℝ) ^ (-12 : ℝ)) ∧
      A.Protected (A.fullImage w) (protectionBudget n θmin) ∧
      ∀ (Ω : Type v) [Fintype Ω] (p : FiniteLaw Ω) (W : Ω → List α),
        (∀ i, (W i).length ≤ 2 * mixerBudget n θ) →
        Mixer A p W ((n : ℝ) ^ (-12 : ℝ)) →
        Nonempty (Physical A (A.fullImage w) p W δ (δ / 100) (mixerBudget n θ)
          (protectionBudget n θmin) ((n : ℝ) ^ e) (n / (n : ℝ) ^ e)) := by
  obtain ⟨d, hd, hd', hi⟩ := eventually_phase_image.{u} hδ hmin ht
  refine ⟨d / 3, by positivity, by linarith only [hd, hd'], ?_⟩
  filter_upwards [hi, eventually_control hδ hd (by linarith only [hd', ht]),
    eventually_gt_atTop 1] with n him hc hn
  obtain ⟨c⟩ := hc
  intro α A β η P w hη h θ hθ hθ' hg
  obtain ⟨hi, hm, hp, ⟨q⟩⟩ := him α A β η P w hη h θ hθ hθ' hg
  refine ⟨hi, hm, hp, ?_⟩
  intro Ω _ p W hW hmix
  apply c.physical q h.dense hp _ hW hmix
  intro u hu
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn' := zero_lt_one.trans hn1
  have hP := zero_le_one.trans h.one_le
  have htime := Selector.initial_cost (n := n) (a := 18 * θmin) hn1
    (by linarith only [hη, hmin]) hP h.price_le
  have hcost := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu)
    (div_nonneg hP (sq_nonneg (n : ℝ)))).trans htime.le
  apply (h.opt.loss_append (u ++ w)).trans
  rw [List.length_append, Nat.cast_add, mul_add, div_mul_eq_mul_div _ _ (w.length : ℝ)]
  apply ((add_le_add hcost le_rfl).trans h.cost_le).trans
  have hpow := Real.rpow_le_rpow_of_exponent_le hn1.le
    (show η ≤ 1 - d by linarith only [hη, hd', ht])
  simpa only [Real.rpow_sub hn', Real.rpow_one] using hpow

end Cerny.Chart
