module

public import Cerny.RecordsRegular
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Part 1, R3. The real monotone profile

Extend the rational profile by the supremum of values at rational powers
to the right. Every continuity point satisfies the two-sided squeeze.
Regular points are dense, and every regular value in the open interval
belongs to a fixed finite list of terminal multiples.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny.Sequence.RankProfile

universe u

variable {S : Sequence.{u}} (P : S.RankProfile)

/-- Values of the rational profile strictly to the right of p. -/
def rightValues (p : ℝ) : Set ℝ := P.power '' {q : ℚ | p < (q : ℝ)}

/-- A monotone extension with specified values from the right. -/
def envelope (p : ℝ) : ℝ := sSup (P.rightValues p)

theorem rightValues_bdd (p : ℝ) : BddAbove (P.rightValues p) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨q, _, rfl⟩
  exact P.power_le_one q

theorem rightValues_nonempty (p : ℝ) : (P.rightValues p).Nonempty := by
  obtain ⟨q, hq⟩ := exists_rat_gt p
  exact ⟨_, q, hq, rfl⟩

theorem envelope_antitone : Antitone P.envelope := by
  intro p q hpq
  apply csSup_le (P.rightValues_nonempty q)
  rintro _ ⟨r, hr, rfl⟩
  exact le_csSup (P.rightValues_bdd p) ⟨r, hpq.trans_lt hr, rfl⟩

theorem regular_of_continuousAt {p : ℝ} (hc : ContinuousAt P.envelope p) :
    P.Regular p (P.envelope p) := by
  constructor
  · intro a ha
    by_contra! h
    apply not_le_of_gt ha
    apply csSup_le (P.rightValues_nonempty p)
    rintro _ ⟨q, hq, rfl⟩
    exact h q hq
  intro b hb
  have hlt : ∀ᶠ t in 𝓝[<] p, P.envelope t < b :=
    (hc.tendsto.eventually (gt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
  have hleft : ∀ᶠ t in 𝓝[<] p, t < p := self_mem_nhdsWithin
  obtain ⟨t, ht, hbt⟩ := (hleft.and hlt).exists
  obtain ⟨q, hq, hqp⟩ := exists_rat_btwn ht
  exact ⟨q, hqp, lt_of_le_of_lt (le_csSup (P.rightValues_bdd t) ⟨q, hq, rfl⟩) hbt⟩

theorem exists_regular_between {p q : ℝ} (hpq : p < q) :
    ∃ t : ℝ, p < t ∧ t < q ∧ P.Regular t (P.envelope t) := by
  have hd := P.envelope_antitone.countable_not_continuousAt.dense_compl ℝ
  obtain ⟨t, hc, ht⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hpq)
  exact ⟨t, ht.1, ht.2, P.regular_of_continuousAt (not_not.mp hc)⟩

namespace Regular

variable {P} {p x : ℝ} (h : P.Regular p x)
include h

theorem le_power {q : ℚ} (hq : (q : ℝ) < p) : x ≤ P.power q := by
  by_contra! hlt
  obtain ⟨r, hr, he⟩ := h.lower _ hlt
  have hqr : q ≤ r := by exact_mod_cast (hq.trans hr).le
  exact not_lt_of_ge (P.power_antitone hqr) he

theorem power_le {q : ℚ} (hq : p < (q : ℝ)) : P.power q ≤ x := by
  by_contra! hlt
  obtain ⟨r, hr, he⟩ := h.upper _ hlt
  have hqr : r ≤ q := by exact_mod_cast (hr.trans hq).le
  exact not_lt_of_ge (P.power_antitone hqr) he

theorem envelope_eq : P.envelope p = x := by
  apply le_antisymm
  · apply csSup_le (P.rightValues_nonempty p)
    rintro _ ⟨r, hr, rfl⟩
    exact h.power_le hr
  by_contra! hlt
  obtain ⟨r, hr, he⟩ := h.lower _ hlt
  exact not_lt_of_ge (le_csSup (P.rightValues_bdd p) ⟨r, hr, rfl⟩) he

theorem between {t : ℝ} (ht : P.Regular t x)
    {q : ℚ} (hl : p < (q : ℝ)) (hu : (q : ℝ) < t) : P.power q = x :=
  le_antisymm (h.power_le hl) (ht.le_power hu)

end Regular

/-- Values on the open interval seen at regular exponents. -/
def levels : Set ℝ := {x | ∃ p : ℝ, 2 < p ∧ p < 3 ∧ P.Regular p x}

theorem finite_levels (hrec : S.RecordBounds) : P.levels.Finite := by
  let K := ⌊1 / P.terminal⌋₊
  let f (k : ℕ) := (k : ℝ) * P.terminal
  apply ((Finset.range (K + 1)).finite_toSet.image f).subset
  rintro x ⟨p, hp, hp', hx⟩
  obtain ⟨k, _, hk⟩ := P.ratio_to_terminal hrec hp.le hp' hx
  have hle : (k : ℝ) ≤ 1 / P.terminal :=
    (le_div_iff₀ (P.terminal_pos hrec)).mpr (hk.symm.trans_le hx.le_one)
  have hnat : k ≤ K := Nat.le_floor hle
  exact ⟨k, Finset.mem_range.mpr (by omega), hk.symm⟩

end Cerny.Sequence.RankProfile
