module

public import Cerny.ChartPhasePhysical
public import Cerny.Effective.Vendor.A.ChartStart
public import Cerny.Effective.Vendor.A.ChartLimit

/-!
# Case B, Part 6.3. The physical chart

Modified copy of `Cerny/ChartPhasePhysical.lean`: `eventually_physical` becomes
`physical_at`, with exponent `stableExp δ θmin / 3` and the size conditions of
`phase_image_at` and `control_at` (at `d = stableExp δ θmin`) as hypotheses.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Chart

open Cerny Cerny.Chart

universe u v

variable {δ θmin : ℝ}

theorem physical_at (hδ : 0 < δ) (hmin : 0 < θmin) (ht : θmin ≤ 1 / 100000) {n : ℕ}
    (hn : 2 ≤ n) (hsbig : 22 ≤ (n : ℝ) ^ (stableExp δ θmin / 2))
    (hidx : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (stableExp δ θmin / 2) ∧ n ≤ 2 ^ (2 ^ i))
    (hbig : 32 < (n : ℝ) ^ (θmin / 16 / 2))
    (hcost : (growthSteps θmin : ℝ) ≤ (n : ℝ) ^ (θmin / 16 / 2))
    (hgain : 2 / δ ≤ (n : ℝ) ^ (θmin / 16 / 2))
    (hi : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ (stableExp δ θmin / 3) ∧ n ≤ 2 ^ (2 ^ i))
    (hcbig : 6 ≤ (n : ℝ) ^ (stableExp δ θmin / 3))
    (hlarge : 1 / δ < (n : ℝ) ^ (stableExp δ θmin / 3))
    (hratio : 2 * (443 + 2 / δ) ≤ (n : ℝ) ^ (stableExp δ θmin / 3))
    (hrare : (2 : ℝ) ^ controlCount δ * (1 + 2 / (δ / 100 * δ)) ≤
      (n : ℝ) ^ (stableExp δ θmin / 3)) :
    ∀ (α : Type u) (A : DFA α (Fin n)) (β η P : ℝ) (w : List α),
      η ≤ θmin → A.PhaseInput δ β η P w →
      ∀ θ : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
      WholeInsertion A (mapBudget n θ) (insertionBudget n θ) ((n : ℝ) ^ (-(θ / 16))) ∧
      HasMixer A (mixerBudget n θ) ((n : ℝ) ^ (-12 : ℝ)) ∧
      A.Protected (A.fullImage w) (protectionBudget n θmin) ∧
      ∀ (Ω : Type v) [Fintype Ω] (p : FiniteLaw Ω) (W : Ω → List α),
        (∀ i, (W i).length ≤ 2 * mixerBudget n θ) →
        Mixer A p W ((n : ℝ) ^ (-12 : ℝ)) →
        Nonempty (Physical A (A.fullImage w) p W δ (δ / 100) (mixerBudget n θ)
          (protectionBudget n θmin) ((n : ℝ) ^ (stableExp δ θmin / 3))
          (n / (n : ℝ) ^ (stableExp δ θmin / 3))) := by
  set d := stableExp δ θmin with hd_def
  have hd : 0 < d := stableExp_pos hmin
  have hd' : d ≤ θmin := stableExp_le hmin
  have him := phase_image_at.{u} hδ hmin ht hn hsbig hidx hbig hcost hgain
  obtain ⟨c⟩ := control_at hδ (by linarith only [hd', ht]) hi (by omega) hcbig hlarge hratio hrare
  intro α A β η P w hη h θ hθ hθ' hg
  obtain ⟨hi, hm, hp, ⟨q⟩⟩ := him α A β η P w hη h θ hθ hθ' hg
  refine ⟨hi, hm, hp, ?_⟩
  intro Ω _ p W hW hmix
  apply c.physical q h.dense hp _ hW hmix
  intro u hu
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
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

end Cerny.Effective.Chart
