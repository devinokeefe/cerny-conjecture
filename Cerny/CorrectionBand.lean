module

public import Cerny.CaseB

/-!
# Part 1.6. A quantitative consequence of the priced exclusion

One pair of rational exponents suffices uniformly for all sufficiently
large automata satisfying the two record bounds. No subsequence or
convergence hypothesis is needed for the finite-size conclusion.
-/

public section

open Filter

namespace Cerny

open RankGrowth

universe u

/-- R3. A fixed interior band contains a linear rank decrease.
The exponent and size threshold precede the choice of alphabet. -/
theorem exists_interior_rank_band {ζ β : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) :
    ∃ δ : ℚ, 0 < δ ∧ δ < 1 / 4 ∧
      ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
        A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
        ζ * (n:ℝ)^3 ≤ A.resetThreshold →
        ζ / 128 * n < (A.minRank (powerBudget n (2 + (δ:ℝ))) : ℝ) -
          A.minRank (powerBudget n (3 - (δ:ℝ) / 2)) := by
  obtain ⟨η, hη, N, hN⟩ := pricedExclusion.{u} ζ β hζ hβ
  obtain ⟨δ, hδ, ht⟩ := exists_rat_btwn
    (show (0:ℝ) < min (1/4) (η/4) by exact lt_min (by norm_num) (by positivity))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ht
  have h₃ : 4 * (δ:ℝ) ≤ η := by linarith only [h₂]
  have htend : Tendsto (fun n : ℕ => (n:ℝ) ^ ((δ:ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop
  refine ⟨δ, by exact_mod_cast hδ, by
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    exact h₁, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2,
    htend.eventually (eventually_ge_atTop 40), htend.eventually (eventually_ge_atTop (2 / ζ)),
    eventually_iteration_index hδ] with n hn hn₂ hT hz hi
  intro ι _ A hc hs hβ' hthreshold
  have hz' : 2 ≤ ζ * (n:ℝ) ^ ((δ:ℝ) / 2) := by
    rw [mul_comm]
    exact (div_le_iff₀ hζ).mp hz
  have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra! hg
  obtain ⟨P, w, hp, hopt, hdense, hprice, hcost⟩ :=
    A.small_price_at_flat_budgets hc hs hthreshold (by exact_mod_cast hn₂)
      hδ h₁.le h₃ hT hz' hi (by rw [← sub_div, div_le_iff₀ hpos]; exact hg)
  exact (hN n hn ι A hc hs hβ' P w hp hopt hdense).elim
    (not_lt_of_ge hprice) (not_lt_of_ge hcost)

/-- R3. The fixed gap persists at the two limiting rational powers. -/
theorem Sequence.RankProfile.interior_band {S : Sequence.{u}} (P : S.RankProfile)
    {ζ β : ℝ} (hζ : 0 < ζ) (hβ : 0 < β)
    (hr : ∀ᶠ i in atTop, (S.A i).StronglyConnected ∧ (S.A i).Synchronizing ∧
      (S.A i).LargeCongruences β ∧ ζ * (S.n i : ℝ)^3 ≤ (S.A i).resetThreshold) :
    ∃ δ : ℚ, 0 < δ ∧ δ < 1 / 4 ∧ ζ / 128 ≤ P.power (2 + δ) - P.power (3 - δ / 2) := by
  obtain ⟨δ, hd, hd', hb⟩ := exists_interior_rank_band.{u} hζ hβ
  refine ⟨δ, hd, hd', ge_of_tendsto
    ((P.tendsto_power (2 + δ)).sub (P.tendsto_power (3 - δ / 2))) ?_⟩
  filter_upwards [hr, S.grows.eventually hb] with i hi h
  let _ : Fintype (S.Letter i) := S.finite i
  have hu := h _ _ hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  unfold Sequence.density
  push_cast
  rw [← sub_div, le_div_iff₀ (S.real_size_pos i)]
  exact hu.le

end Cerny
