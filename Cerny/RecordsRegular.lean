module

public import Cerny.RecordsFixedLimit
public import Cerny.RecordsIntegral

/-!
# Part 1, R3. Interior limits and stable returned images

A two-sided rational squeeze at p gives the limiting density at the exact
power and at every constant multiple of that power. The same squeeze
controls returns to a minimizing image. The terminal image instead uses
the universal lower bound for all subcubic budgets.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny

theorem powerBudget_le {n : ℕ} (p : ℝ) :
    (powerBudget n p : ℝ) ≤ (n : ℝ) ^ p := Nat.floor_le (by positivity)

theorem powerBudget_mono {n : ℕ} (hn : 1 ≤ (n : ℝ)) :
    Monotone (powerBudget n) :=
  fun _ _ h => Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn h)

namespace Sequence

universe u

variable {S : Sequence.{u}}

/-- A given sequence of words has cost bounded by a constant times n^p. -/
def WithinPower (S : Sequence.{u}) (p : ℝ) (w : (i : ℕ) → List (S.Letter i)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ((w i).length : ℝ) ≤ C * (S.n i : ℝ) ^ p

theorem WithinPower.mono {p q : ℝ} {w : (i : ℕ) → List (S.Letter i)}
    (hw : S.WithinPower p w) (hpq : p ≤ q) : S.WithinPower q w := by
  obtain ⟨C, hC, hb⟩ := hw
  exact ⟨C, hC, fun i => (hb i).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (S.real_size_one i) hpq) hC)⟩

theorem WithinPower.append {p : ℝ} {a b : (i : ℕ) → List (S.Letter i)}
    (ha : S.WithinPower p a) (hb : S.WithinPower p b) :
    S.WithinPower p (fun i => a i ++ b i) := by
  obtain ⟨C, hC, hc⟩ := ha
  obtain ⟨D, hD, hd⟩ := hb
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro i
  rw [List.length_append, Nat.cast_add, add_mul]
  exact add_le_add (hc i) (hd i)

theorem withinPower_of_square {J : ℕ} {v : (i : ℕ) → List (S.Letter i)}
    (hv : ∀ i, (v i).length ≤ J * S.n i ^ 2) : S.WithinPower 2 v := by
  refine ⟨J, Nat.cast_nonneg _, fun i => ?_⟩
  rw [Real.rpow_two]
  exact_mod_cast hv i

theorem WithinPower.eventually_le {p q : ℝ} {w : (i : ℕ) → List (S.Letter i)}
    (hw : S.WithinPower p w) (hpq : p < q) :
    ∀ᶠ i in atTop, (w i).length ≤ powerBudget (S.n i) q := by
  obtain ⟨C, _, hb⟩ := hw
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hpq)).comp S.size_tendsto
  filter_upwards [ht.eventually (eventually_ge_atTop C)] with i hi
  apply Nat.le_floor
  have hn := S.real_size_pos i
  change C ≤ (S.n i : ℝ) ^ (q - p) at hi
  apply (hb i).trans
  apply (mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq
  rw [← Real.rpow_add hn, sub_add_cancel]

theorem WithinPower.subcubic {p : ℝ} {w : (i : ℕ) → List (S.Letter i)}
    (hw : S.WithinPower p w) (hp : p < 3) :
    S.Subcubic (fun i => (w i).length) := by
  obtain ⟨q, hpq, hq⟩ := exists_between hp
  have hu : S.Subcubic (fun i => powerBudget (S.n i) q) := S.subcubic_power hq
  unfold Subcubic at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun i => by positivity
  filter_upwards [hw.eventually_le hpq] with i hi
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)

/-- A sequence of words minimizing rank at the same fixed power throughout. -/
def MinimizesAt (S : Sequence.{u}) (p : ℝ) (a : (i : ℕ) → List (S.Letter i)) : Prop :=
  ∀ i, (a i).length ≤ powerBudget (S.n i) p ∧
    (S.A i).rank (a i) = (S.A i).minRank (powerBudget (S.n i) p)

theorem exists_minimizesAt (S : Sequence.{u}) (p : ℝ) :
    ∃ a, S.MinimizesAt p a := by
  choose a ha using fun i => (S.A i).exists_minRank (powerBudget (S.n i) p)
  exact ⟨a, ha⟩

theorem MinimizesAt.within {p : ℝ} {a : (i : ℕ) → List (S.Letter i)}
    (ha : S.MinimizesAt p a) : S.WithinPower p a := by
  refine ⟨1, zero_le_one, fun i => ?_⟩
  rw [one_mul]
  exact (Nat.cast_le.mpr (ha i).1).trans (powerBudget_le p)

namespace RankProfile

variable (P : S.RankProfile)

/-- Both rational one-sided envelopes agree at the specified exponent. -/
structure Regular (p x : ℝ) : Prop where
  lower : ∀ a : ℝ, a < x → ∃ r : ℚ, p < (r : ℝ) ∧ a < P.power r
  upper : ∀ b : ℝ, x < b → ∃ r : ℚ, (r : ℝ) < p ∧ P.power r < b

namespace Regular

variable {P} {p x : ℝ} (h : P.Regular p x)
include h

theorem eventual_lower {a : (i : ℕ) → List (S.Letter i)} (ha : S.WithinPower p a)
    (b : ℝ) (hb : b < x) : ∀ᶠ i in atTop, b < S.wordDensity i (a i) := by
  obtain ⟨r, hr, hlt⟩ := h.lower b hb
  filter_upwards [ha.eventually_le hr, (P.tendsto_power r).eventually (lt_mem_nhds hlt)]
    with i hi hg
  exact hg.trans_le (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((S.A i).minRank_le hi)) (Nat.cast_nonneg _))

theorem eventual_upper {a : (i : ℕ) → List (S.Letter i)} (ha : S.MinimizesAt p a)
    (b : ℝ) (hb : x < b) : ∀ᶠ i in atTop, S.wordDensity i (a i) < b := by
  obtain ⟨r, hr, hlt⟩ := h.upper b hb
  filter_upwards [(P.tendsto_power r).eventually (gt_mem_nhds hlt)] with i hg
  unfold wordDensity
  rw [(ha i).2]
  exact lt_of_le_of_lt
    (S.density_antitone i (powerBudget_mono (S.real_size_one i) hr.le)) hg

theorem tendsto_min {a : (i : ℕ) → List (S.Letter i)} (ha : S.MinimizesAt p a) :
    Tendsto (fun i => S.wordDensity i (a i)) atTop (𝓝 x) :=
  tendsto_order.mpr ⟨h.eventual_lower ha.within, h.eventual_upper ha⟩

theorem tendsto_return {a u : (i : ℕ) → List (S.Letter i)}
    (ha : S.MinimizesAt p a) (hu : S.WithinPower p u) :
    Tendsto (fun i => S.wordDensity i (a i ++ u i)) atTop (𝓝 x) := by
  apply tendsto_order.mpr
  refine ⟨h.eventual_lower (ha.within.append hu), ?_⟩
  intro b hb
  filter_upwards [h.eventual_upper ha b hb] with i hg
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((S.A i).rank_append_le_left _ _)) (Nat.cast_nonneg _)) hg

theorem terminal_le (hp : p < 3) : P.terminal ≤ x := by
  obtain ⟨a, ha⟩ := S.exists_minimizesAt p
  apply P.terminal_le_of_subcubic (ha.within.subcubic hp)
  have hlim := h.tendsto_min ha
  apply hlim.congr'
  filter_upwards with i
  unfold density wordDensity DFA.rankR
  have he := (S.A i).minRank_antitone (ha i).1
  have he' := (S.A i).minRank_le (w := a i) le_rfl
  rw [show (S.A i).minRank (a i).length = (S.A i).rank (a i) from
    le_antisymm he' ((ha i).2.trans_le he)]

theorem le_one : x ≤ 1 := by
  obtain ⟨a, ha⟩ := S.exists_minimizesAt p
  apply le_of_tendsto (h.tendsto_min ha)
  filter_upwards with i
  unfold wordDensity
  rw [(ha i).2]
  exact S.density_le_one i _

end Regular

theorem stable_returns_of_regular {p q x z : ℝ} {a b : (i : ℕ) → List (S.Letter i)}
    (ha : S.MinimizesAt p a) (hb : S.MinimizesAt q b)
    (hp : 2 ≤ p) (hpq : p ≤ q) (hx : P.Regular p x) (hz : P.Regular q z) :
    S.StableReturns a b x z := by
  intro J v hv
  have hvp := (withinPower_of_square hv).mono hp
  exact ⟨hx.tendsto_return ha (hvp.append ha.within),
    hz.tendsto_return hb ((hvp.mono hpq).append ((ha.within.mono hpq).append hb.within))⟩

theorem stable_returns_terminal {p x : ℝ} {a b : (i : ℕ) → List (S.Letter i)}
    (ha : S.MinimizesAt p a) (hb : S.Subcubic (fun i => (b i).length))
    (hb' : Tendsto (fun i => S.wordDensity i (b i)) atTop (𝓝 P.terminal))
    (hp : 2 ≤ p) (hp' : p < 3) (hx : P.Regular p x) :
    S.StableReturns a b x P.terminal := by
  intro J v hv
  have hvp := (withinPower_of_square hv).mono hp
  refine ⟨hx.tendsto_return ha (hvp.append ha.within), ?_⟩
  let u (i : ℕ) := b i ++ (v i ++ (a i ++ b i))
  have hsu : S.Subcubic (fun i => (u i).length) := by
    simp only [u, List.length_append]
    exact hb.add ((hvp.subcubic hp').add ((ha.within.subcubic hp').add hb))
  apply tendsto_order.mpr
  constructor
  · intro d hd
    filter_upwards [P.eventually_density_gt hsu hd] with i hi
    exact hi.trans_le (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((S.A i).minRank_le (w := u i) le_rfl)) (Nat.cast_nonneg _))
  intro d hd
  filter_upwards [hb'.eventually (gt_mem_nhds hd)] with i hi
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((S.A i).rank_append_le_left _ _)) (Nat.cast_nonneg _)) hi

/-- Every pair of interior regular densities in increasing exponent order
has positive integral ratio. -/
theorem ratio_of_regular (hrec : S.RecordBounds) {p q x z : ℝ}
    (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q < 3)
    (hx : P.Regular p x) (hz : P.Regular q z) :
    ∃ k : ℕ, 0 < k ∧ x = k * z := by
  obtain ⟨a, ha⟩ := S.exists_minimizesAt p
  obtain ⟨b, hb⟩ := S.exists_minimizesAt q
  have hpos := P.terminal_pos hrec
  obtain ⟨_, _, _, _, he⟩ := hrec
  exact integer_ratio (hpos.trans_le (hx.terminal_le (hpq.trans_lt hq)))
    (hpos.trans_le (hz.terminal_le hq)) (hx.tendsto_min ha) (hz.tendsto_min hb)
    (he.mono fun _ h => h.1) (P.stable_returns_of_regular ha hb hp hpq hx hz)

/-- The denominator may additionally be the terminal density, with no
claim that this equals the last interior interval. -/
theorem ratio_to_terminal (hrec : S.RecordBounds) {p x : ℝ}
    (hp : 2 ≤ p) (hp' : p < 3) (hx : P.Regular p x) :
    ∃ k : ℕ, 0 < k ∧ x = k * P.terminal := by
  obtain ⟨a, ha⟩ := S.exists_minimizesAt p
  obtain ⟨_, _, b, _, hb, hb'⟩ := P.exists_fixed_price hrec
  have hpos := P.terminal_pos hrec
  obtain ⟨_, _, _, _, he⟩ := hrec
  exact integer_ratio (hpos.trans_le (hx.terminal_le hp')) hpos
    (hx.tendsto_min ha) hb' (he.mono fun _ h => h.1)
    (P.stable_returns_terminal ha hb hb' hp hp' hx)

end RankProfile

end Sequence

end Cerny
