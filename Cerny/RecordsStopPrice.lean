module

public import Cerny.RecordsStopCheap

/-!
# The pre-two chart. Interior price words from the shorter comparison
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}


open Filter
open scoped Topology

variable {S : Sequence.{u}} {P : S.RankProfile} {p t x : ℝ}

open RankGrowth Sequence

theorem price_length {a Q d : ℝ} {L : ℕ} {w : List ι} (hopt : A.PriceMinimizer ((n : ℝ) ^ (1 - Q)) w)
    (hc : A.WordComparison L (1 / 2)) (hlen : (L:ℝ) ≤ (n:ℝ)^a) (hn : 2 ≤ (n : ℝ))
    (ha : 1 ≤ a) (had : a ≤ d) (hQ : Q ≤ 2)
    (hlarge : 40 ≤ (n : ℝ) ^ (d - Q))
    (hsmall : 64 * (A.rankR (powerBudget n a) - A.rankR (powerBudget n d)) ≤
      A.rankR (powerBudget n d) / 2) :
    (w.length : ℝ) ≤ 9 * (Real.log n / Real.log 2) * (n : ℝ) ^ a := by
  let p := (n : ℝ) ^ (1 - Q)
  let X := (n : ℝ) ^ a
  let Y := Real.log n / Real.log 2
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hp : 0 < p := Real.rpow_pos_of_pos hn0 _
  have hX : 0 < X := Real.rpow_pos_of_pos hn0 _
  have hY : 1 ≤ Y := by
    unfold Y
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) hn
  have hbase : 1 ≤ p * X := by
    unfold p X
    rw [← Real.rpow_add hn0]
    exact Real.one_le_rpow hn1 (by linarith)
  have hbase' : 1 ≤ Y * (p * X) := one_le_mul_of_one_le_of_one_le hY hbase
  have hprice : 20 * (Fintype.card (Fin n) : ℝ) ≤ p * powerBudget n d := by
    rw [Fintype.card_fin]
    exact power_budget_covers hn (by linarith) hlarge
  obtain ⟨i, hi, hsize⟩ := logarithmic_index hn
  have hi' : Fintype.card (Fin n) ≤ 2 ^ (2 ^ i) := by rwa [Fintype.card_fin]
  have hb := hopt.iterated_price_one hc hp hprice
    (powerBudget_mono hn1 had) hsmall i hi'
  have hs : (powerBudget n a : ℝ) + L ≤ 2 * X := by
    unfold X
    linarith only [hlen, powerBudget_le (n := n) a]
  have hY0 : 0 ≤ Y := by linarith only [hY]
  have hl : 2 * p * (2 : ℝ) ^ i ≤ 2 * p * (2 * Y) :=
    mul_le_mul_of_nonneg_left hi (by positivity)
  have ht := mul_le_mul hl hs (by positivity) (by positivity)
  apply le_of_mul_le_mul_left _ hp
  change p * w.length ≤ 2 * p * (2 : ℝ) ^ i * ((powerBudget n a : ℝ) + L) + 1 at hb
  change p * (w.length : ℝ) ≤ p * (9 * Y * X)
  linarith only [hb, ht, hbase']

theorem twice_fits (S : Sequence.{u}) (h : p < t) :
    ∀ᶠ i in atTop, ↑(2*powerBudget (S.n i) p) ≤ (S.n i:ℝ)^t := by
  have hh := (tendsto_rpow_atTop (sub_pos.mpr h)).comp S.size_tendsto
  filter_upwards [hh.eventually (eventually_ge_atTop 2)] with i hz
  rw [Nat.cast_mul,Nat.cast_ofNat]
  change (2:ℝ) ≤ (S.n i:ℝ)^(t-p) at hz
  refine (mul_le_mul hz (powerBudget_le p) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (S.real_size_pos i), sub_add_cancel]

theorem Cheap.compare (c : Cheap S p) (hr : S.RecordBounds) (ht : p < t) :
    ∀ᶠ i in atTop, ∃ L : ℕ, (S.A i).WordComparison L (1/2) ∧
      (L:ℝ) ≤ (S.n i:ℝ)^t := by
  obtain ⟨_,_,_,_,he⟩ := hr
  filter_upwards [he,c.mix,twice_fits S ht] with i hi hm hsize
  have hn := S.real_size_one i
  have hε := Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (-12:ℝ) ≤ -2)
  rw [Real.rpow_neg (S.real_size_pos i).le 2,Real.rpow_two,← one_div] at hε
  have hc := hm.wordComparison hi.1 (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hc
  refine ⟨_,hc,le_trans (Nat.cast_le.mpr ?_) hsize⟩
  have hu : S.n i ≤ powerBudget (S.n i) p := by
    apply Nat.le_floor
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn c.lower.le
  omega

theorem Cheap.interior (c : Cheap S p) {a Q d x : ℝ} (hrec : S.RecordBounds)
    (ha'local : p < a) (haQ : a < Q) (hQd : Q < d) (hd : d < 2)
    (ha' : P.Regular a x) (hd' : P.Regular d x)
    {w : (i : ℕ) → List (S.Letter i)} (hw : S.InteriorPrice Q w) :
    Tendsto (fun i => S.wordDensity i (w i)) atTop (𝓝 x) ∧
    ∀ᶠ i in atTop, ((w i).length : ℝ) ≤
      9 * (Real.log (S.n i) / Real.log 2) * (S.n i : ℝ) ^ a := by
  have ha := (c.lower.trans ha'local).le
  have hx := (P.terminal_pos hrec).trans_le (hd'.terminal_le (by linarith only [hd]))
  have he := c.compare hrec ha'local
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
  obtain ⟨L,hcomp,ht⟩ := hi
  apply price_length (hw i) hcomp ht hsize ha (haQ.trans hQd).le (hQd.trans hd).le hc
  change 128 * (S.density i (powerBudget (S.n i) a) -
      S.density i (powerBudget (S.n i) d)) < S.density i (powerBudget (S.n i) d) at hg
  unfold Sequence.density at hg
  rw [← sub_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right (S.real_size_pos i)] at hg
  linarith only [hg]

end Cerny.Rowan
