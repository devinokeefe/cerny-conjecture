module

public import Cerny.RecordsInterior
public import Cerny.RecordsPlateaux

/-!
# Part 1, R2–R3. Interior charts on an open plateau

For any fixed interior price exponent Q, the same globally minimizing
words converge to the plateau's density and have lengths negligible at
every exponent strictly above the left endpoint.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny.Sequence

universe u

variable {S : Sequence.{u}}

/-- Global rank-price optima at n^(1−Q). -/
def InteriorPrice (S : Sequence.{u}) (Q : ℝ) (w : (i : ℕ) → List (S.Letter i)) : Prop :=
  ∀ i, (S.A i).PriceMinimizer ((S.n i : ℝ) ^ (1 - Q)) (w i)

theorem exists_interior_price (S : Sequence.{u}) (Q : ℝ) : ∃ w, S.InteriorPrice Q w := by
  have he (i : ℕ) := (S.A i).exists_priceMinimizer
    (Real.rpow_nonneg (Nat.cast_nonneg (S.n i)) (1 - Q))
  choose w hw using he
  exact ⟨w, hw⟩

theorem negligible_length_of_log_bound {a p : ℝ} (hp : a < p)
    {w : (i : ℕ) → List (S.Letter i)}
    (hb : ∀ᶠ i in atTop, ((w i).length : ℝ) ≤
      9 * (Real.log (S.n i) / Real.log 2) * (S.n i : ℝ) ^ a) :
    Tendsto (fun i => ((w i).length : ℝ) / (S.n i : ℝ) ^ p) atTop (𝓝 0) := by
  have hl := (isLittleO_log_rpow_atTop (sub_pos.mpr hp)).tendsto_div_nhds_zero.comp S.size_tendsto
  have ht : Tendsto (fun i => 9 / Real.log 2 *
      (Real.log (S.n i) / (S.n i : ℝ) ^ (p - a))) atTop (𝓝 0) := by
    simpa using hl.const_mul (9 / Real.log 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [hb] with i hi
  have hn := S.real_size_pos i
  apply (div_le_div_of_nonneg_right hi (Real.rpow_nonneg hn.le p)).trans_eq
  rw [Real.rpow_sub hn]
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  field_simp

namespace RankProfile

variable {P : S.RankProfile}

theorem Regular.tendsto_budget {p x : ℝ} (h : P.Regular p x) :
    Tendsto (fun i => S.density i (powerBudget (S.n i) p)) atTop (𝓝 x) := by
  obtain ⟨a, ha⟩ := S.exists_minimizesAt p
  apply (h.tendsto_min ha).congr'
  filter_upwards with i
  unfold density wordDensity DFA.rankR
  rw [(ha i).2]

theorem interior_estimates {a Q d x : ℝ} (hrec : S.RecordBounds)
    (ha : 2 ≤ a) (haQ : a < Q) (hQd : Q < d) (hd : d < 3)
    (ha' : P.Regular a x) (hd' : P.Regular d x)
    {w : (i : ℕ) → List (S.Letter i)} (hw : S.InteriorPrice Q w) :
    Tendsto (fun i => S.wordDensity i (w i)) atTop (𝓝 x) ∧
    ∀ᶠ i in atTop, ((w i).length : ℝ) ≤
      9 * (Real.log (S.n i) / Real.log 2) * (S.n i : ℝ) ^ a := by
  have hx := (P.terminal_pos hrec).trans_le (hd'.terminal_le hd)
  obtain ⟨_, _, _, _, he⟩ := hrec
  have hn := S.size_tendsto.eventually (eventually_ge_atTop 2)
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hQd)).comp S.size_tendsto
  have hlarge := hlim.eventually (eventually_ge_atTop 40)
  have hgap := ((ha'.tendsto_budget.sub hd'.tendsto_budget).const_mul 128).eventually_lt
    hd'.tendsto_budget (by linarith only [hx])
  constructor
  · have hzero : Tendsto (fun i => 1 / (S.n i : ℝ) ^ (Q - a)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (sub_pos.mpr haQ)).comp S.size_tendsto)
    have hupper := ha'.tendsto_budget.add hzero
    rw [add_zero] at hupper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hd'.tendsto_budget hupper
    · filter_upwards [hn, hlarge] with i hsize hc
      exact ((hw i).interior_rank (a := a) hsize (show 1 ≤ d by linarith) hc).1
    filter_upwards [hn, hlarge] with i hsize hc
    exact ((hw i).interior_rank (a := a) hsize (show 1 ≤ d by linarith) hc).2
  filter_upwards [he, hn, hlarge, hgap] with i hi hsize hc hg
  apply (hw i).interior_length hi.1 hsize ha (haQ.trans hQd).le (hQd.trans hd).le hc
  change 128 * (S.density i (powerBudget (S.n i) a) -
      S.density i (powerBudget (S.n i) d)) < S.density i (powerBudget (S.n i) d) at hg
  unfold density at hg
  rw [← sub_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right (S.real_size_pos i)] at hg
  linarith only [hg]

theorem ConstantOn.interior_chart {l r Q x : ℝ}
    (h : P.ConstantOn l r x) (hrec : S.RecordBounds)
    (hl : 2 ≤ l) (hr : r ≤ 3) (hQ : l < Q) (hQ' : Q < r)
    {w : (i : ℕ) → List (S.Letter i)} (hw : S.InteriorPrice Q w) :
    Tendsto (fun i => S.wordDensity i (w i)) atTop (𝓝 x) ∧
    ∀ p : ℝ, l < p →
      Tendsto (fun i => ((w i).length : ℝ) / (S.n i : ℝ) ^ p) atTop (𝓝 0) := by
  obtain ⟨d, hQd, hdr⟩ := exists_between hQ'
  have hmain (a : ℝ) (hla : l < a) (haQ : a < Q) :=
    interior_estimates hrec (hl.trans hla.le) haQ hQd (hdr.trans_le hr)
      (h.regular hla (haQ.trans hQ')) (h.regular (hQ.trans hQd) hdr) hw
  constructor
  · obtain ⟨a, hla, haQ⟩ := exists_between hQ
    exact (hmain a hla haQ).1
  intro p hp
  obtain ⟨a, hla, ha⟩ := exists_between (lt_min hp hQ)
  exact negligible_length_of_log_bound (lt_min_iff.mp ha).1
    (hmain a hla (lt_min_iff.mp ha).2).2

end RankProfile

end Cerny.Sequence
