module

public import Cerny.Chart
public import Cerny.Effective.Vendor.A.ChartPhasePhysical
public import Cerny.Effective.Vendor.A.ChartCost

/-!
# Case B, Parts 6.1, 6.3 and 6.4. Combined chart theorem

Modified copy of `Cerny/Chart.lean`: `eventually_chart` becomes `chart_bound_at`, with
exponent `e = stableExp δ θmin / 3` and the size conditions of `physical_at` and
`terminal_cost_at` as hypotheses.
-/

@[expose] public section

noncomputable section

namespace Cerny.Effective.Chart

open Cerny Cerny.Chart

universe u v

variable {δ θmin : ℝ}

theorem chart_bound_at (hδ : 0 < δ) (hmin : 0 < θmin) (ht : θmin ≤ 1 / 100000) {n : ℕ}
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
      (n : ℝ) ^ (stableExp δ θmin / 3))
    (htcost : 400 / δ ≤ (n : ℝ) ^ θmin) :
    ∀ (α : Type u) (A : DFA α (Fin n)) (β η P : ℝ) (w : List α),
      η ≤ θmin → A.PhaseInput δ β η P w →
      ∀ θ : ℝ, θmin ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
      WholeInsertion A (mapBudget n θ) (insertionBudget n θ) ((n : ℝ) ^ (-(θ / 16))) ∧
      HasMixer A (mixerBudget n θ) ((n : ℝ) ^ (-12 : ℝ)) ∧
      A.Protected (A.fullImage w) (protectionBudget n θmin) ∧
      ∀ (Ω : Type v) [Fintype Ω] (p : FiniteLaw Ω) (W : Ω → List α),
        (∀ i, (W i).length ≤ 2 * mixerBudget n θ) →
        Mixer A p W ((n : ℝ) ^ (-12 : ℝ)) →
        ∃ (q : Physical A (A.fullImage w) p W δ (δ / 100) (mixerBudget n θ)
              (protectionBudget n θmin) ((n : ℝ) ^ (stableExp δ θmin / 3))
              (n / (n : ℝ) ^ (stableExp δ θmin / 3)))
          (t : Terminal A (A.fullImage w) p W (δ / 100) (P / (n : ℝ) ^ 2) ((n : ℝ) ^ η)),
          ∀ Y : Finset (Fin n),
            (∀ y ∈ Y, A.pushRow t.ℓ (meanCounts A (A.fullImage w) p W) y ≤ 1 + δ / 100) →
            ∀ u : List α, u.length ≤ 5 * q.L →
            p.prob (fun i => ∃ y ∈ Y, q.k <
              ∑ x ∈ fibre A t.ℓ y, counts A q.X (u ++ W i) x) ≤
                (n : ℝ) ^ (-(stableExp δ θmin / 3)) := by
  set e := stableExp δ θmin / 3 with he_def
  have he' : e ≤ θmin := by
    have := stableExp_le (δ := δ) hmin; have := stableExp_pos (δ := δ) hmin
    rw [he_def]; linarith
  have hphys := physical_at.{u, v} hδ hmin ht hn hsbig hidx hbig hcost hgain hi hcbig hlarge
    hratio hrare
  have hcost := terminal_cost_at hδ hmin ht (show 1 < n by omega) htcost
  intro α A β η P w hη h θ hθ hθ' hg
  obtain ⟨hi, hm, hp, hq⟩ := hphys α A β η P w hη h θ hθ hθ' hg
  refine ⟨hi, hm, hp, ?_⟩
  intro Ω _ p W hW hmix
  obtain ⟨q⟩ := hq Ω p W hW hmix
  have hr : ((A.fullImage w).card : ℝ) ≤ n := by
    exact_mod_cast (A.rank_le_card w).trans_eq (Fintype.card_fin n)
  have hP := zero_le_one.trans h.one_le
  have hp0 := div_nonneg hP (sq_nonneg (n : ℝ))
  obtain ⟨hC, hrate⟩ := hcost P η e _ hP h.price_le hη he' hr
  have hroom := q.room
  have hcov := q.cover
  have hw (i : Ω) : P / (n : ℝ) ^ 2 * (W i).length ≤ 1 := by
    specialize hW i
    apply le_trans _ hC
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hp0
  have hE : 1 + P / (n : ℝ) ^ 2 * w.length ≤ (n : ℝ) ^ η := by
    rw [div_mul_eq_mul_div]
    exact h.cost_le
  have hτ : 0 < δ / 100 := by positivity
  obtain ⟨t⟩ := terminal_of_price p hp0 hτ.le hE hw h.opt
  refine ⟨q, t, ?_⟩
  intro Y hY v hv
  have hn : 0 < (n : ℝ) := (Nat.cast_pos.mpr (A.rank_pos w)).trans_le hr
  have hδ' : δ ≤ 1 := (mul_le_mul_iff_left₀ hn).mp
    (by rw [one_mul]; exact h.dense.trans hr)
  have hs := q.short
  have hbad := t.overfull q (A.fullImage_nonempty w) hmix hW hp0 hC
    (by linarith only [hδ']) hY v (by omega)
  exact (mul_le_mul_iff_right₀ hτ).mp (hbad.trans hrate)

end Cerny.Effective.Chart
