module

public import Cerny.Records
public import Cerny.RecordsPowers

/-!
# Part 1.6. From the finite priced exclusion to case B

At the exponent supplied by the priced exclusion, choose one sufficiently
small positive rational δ. Flatness is used only at the two rational powers
2+δ and 3−δ/2. Thus no rate of convergence, common exceptional set over
all exponents or additional regularity of the rank profile is required.
-/

@[expose] public section

open Filter
open scoped Topology

universe u

namespace DFA

open Cerny.RankGrowth

variable {α : Type u} {n : ℕ} (A : DFA α (Fin n))

/-- A linear reset obstruction keeps rank linear up to the explicit budget. -/
theorem rankR_ge_of_budget {ζ : ℝ} {H : ℕ} (hs : A.Synchronizing)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold) (hH : 2 * (H : ℝ) ≤ ζ * (n : ℝ) ^ 3) :
    ζ * n ≤ A.rankR H := by
  have hn : (0 : ℝ) < n := by
    have := A.card_pos
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn)
  unfold rankR
  linarith only [A.resetThreshold_minRank_real hs H, ht, hH]

/-- Finite obstruction to the quantified price conclusion. -/
theorem small_price_at_flat_budgets {ζ δ η : ℝ}
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (ht : ζ * (n : ℝ) ^ 3 ≤ A.resetThreshold)
    (hn : 2 ≤ (n : ℝ)) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hη : 4 * δ ≤ η)
    (hT : 40 ≤ (n : ℝ) ^ (δ / 2)) (hζ : 2 ≤ ζ * (n : ℝ) ^ (δ / 2))
    (hiter : ∃ i : ℕ, (2 : ℝ) ^ i ≤ (n : ℝ) ^ δ ∧ n ≤ 2 ^ (2 ^ i))
    (hgap : A.rankR ⌊(n : ℝ) ^ (2 + δ)⌋₊ / n -
      A.rankR ⌊(n : ℝ) ^ (3 - δ / 2)⌋₊ / n ≤ ζ / 128) :
    ∃ (P : ℝ) (w : List α), 1 ≤ P ∧ A.PriceMinimizer (P / (n : ℝ) ^ 2) w ∧
      ζ * n ≤ A.rank w ∧ P ≤ (n : ℝ) ^ η ∧ 1 + P * w.length / (n : ℝ) ^ 2 ≤ (n : ℝ) ^ η := by
  let s := ⌊(n : ℝ) ^ (2 + δ)⌋₊
  let H := ⌊(n : ℝ) ^ (3 - δ / 2)⌋₊
  let P := (n : ℝ) ^ δ
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hn1 hδ.le
  have hp : 0 < P / (n : ℝ) ^ 2 := div_pos (by linarith only [hP]) (sq_pos_of_pos hn0)
  obtain ⟨w, hw⟩ := A.exists_priceMinimizer hp.le
  obtain ⟨hsh, hprice, hbudget⟩ := price_budget_bounds hn hδ' hT hζ
  have hH : ζ * n ≤ A.rankR H := A.rankR_ge_of_budget hs ht hbudget
  have hb : 20 * (Fintype.card (Fin n) : ℝ) ≤ P / (n : ℝ) ^ 2 * H := by
    rw [Fintype.card_fin]
    exact hprice
  have hdense := hw.rankR_le_of_price_budget hp (H := H) (by
    rw [Fintype.card_fin]
    linarith only [hprice, hn0])
  refine ⟨P, w, hP, hw, hH.trans hdense,
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hδ, hη]), ?_⟩
  have hsmall : 64 * (A.rankR s - A.rankR H) ≤ A.rankR H / 2 := by
    change A.rankR s / n - A.rankR H / n ≤ ζ / 128 at hgap
    rw [← sub_div, div_le_iff₀ hn0] at hgap
    linarith only [hgap, hH]
  obtain ⟨i, hi, hbig⟩ := hiter
  have hsize : Fintype.card (Fin n) ≤ 2 ^ (2 ^ i) := by rwa [Fintype.card_fin]
  have hbound := hw.iterated_price_one hc.quadratic_comparison hp hb hsh hsmall i hsize
  rw [Fintype.card_fin, Nat.cast_pow] at hbound
  exact price_cost_bound hn1 hδ hη hT hi hbound

end DFA

namespace Cerny

open RankGrowth

/-- Every fixed small positive exponent eventually admits a cheap minimizer
under the record bounds and a flat profile. The exponent can be chosen
after the reset and congruence constants are fixed. -/
theorem Sequence.eventually_flat_price {S : Sequence.{u}} {L ζ : ℝ}
    (hflat : S.FlatProfile L) (hζ : 0 < ζ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, (S.A i).StronglyConnected → (S.A i).Synchronizing →
      ζ * (S.n i : ℝ) ^ 3 ≤ ((S.A i).resetThreshold : ℝ) →
      ∃ (P : ℝ) (w : List (S.Letter i)), 1 ≤ P ∧
        (S.A i).PriceMinimizer (P / (S.n i : ℝ) ^ 2) w ∧
        ζ * (S.n i : ℝ) ≤ ((S.A i).rank w : ℝ) ∧
        P ≤ (S.n i : ℝ) ^ η ∧ 1 + P * w.length / (S.n i : ℝ) ^ 2 ≤ (S.n i : ℝ) ^ η := by
  obtain ⟨δ, hδ, hd⟩ := exists_rat_btwn (show (0 : ℝ) < min (1 / 4) (η / 4) by
    exact lt_min (by norm_num) (by positivity))
  have hd1 : (δ : ℝ) < 1 / 4 := (lt_min_iff.mp hd).1
  have hd2 : 4 * (δ : ℝ) ≤ η := by linarith only [(lt_min_iff.mp hd).2]
  have hq0 : (0 : ℚ) < δ := by exact_mod_cast hδ
  have hq1 : δ < 1 := by exact_mod_cast (show (δ : ℝ) < 1 by linarith)
  have hs := hflat (2 + δ) (by linarith) (by linarith)
  have hh := hflat (3 - δ / 2) (by linarith) (by linarith)
  push_cast at hs hh
  have hlim := hs.sub hh
  rw [sub_self] at hlim
  have hgap := hlim.eventually (gt_mem_nhds (show 0 < ζ / 128 by positivity))
  have hpow : Tendsto (fun i => (S.n i : ℝ) ^ ((δ : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hδ)).comp (tendsto_natCast_atTop_atTop.comp S.grows)
  filter_upwards [S.grows.eventually (eventually_ge_atTop 2),
    hpow.eventually (eventually_ge_atTop 40), hpow.eventually (eventually_ge_atTop (2 / ζ)),
    S.grows.eventually (eventually_iteration_index hδ), hgap] with i hn hT hZ hi hg
  intro hc hsync ht
  have hz : 2 ≤ ζ * (S.n i : ℝ) ^ ((δ : ℝ) / 2) := by
    rw [mul_comm]
    exact (div_le_iff₀ hζ).mp hZ
  exact (S.A i).small_price_at_flat_budgets hc hsync ht (by exact_mod_cast hn)
    hδ hd1.le hd2 hT hz hi (le_of_lt hg)

/-- The finite priced exclusion implies the exact case B target. -/
theorem caseBExclusion_of_pricedExclusion (hp : PricedExclusion.{u}) : CaseBExclusion.{u} := by
  intro S hrec L hflat
  obtain ⟨ζ, β, hζ, hβ, he⟩ := hrec
  obtain ⟨η, hη, N, hN⟩ := hp ζ β hζ hβ
  obtain ⟨i, ⟨hstrong, hsync, hclasses, ht⟩, hn, hf⟩ :=
    (he.and ((S.grows.eventually (eventually_ge_atTop N)).and
      (Sequence.eventually_flat_price hflat hζ hη))).exists
  obtain ⟨P, w, hone, hopt, hdense, hprice, hcost⟩ := hf hstrong hsync ht
  let _ : Fintype (S.Letter i) := S.finite i
  exact (hN _ hn _ _ hstrong hsync hclasses P w hone hopt hdense).elim
    (not_lt_of_ge hprice) (not_lt_of_ge hcost)

end Cerny
