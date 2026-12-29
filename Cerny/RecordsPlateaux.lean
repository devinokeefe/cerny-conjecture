module

public import Cerny.RecordsEnvelope
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Part 1, R3. Finitely many interior plateaus

A point is exceptional if no neighborhood of it has constant rational
profile. The set of regular levels seen strictly to the left distinguishes
any two exceptional points. It takes values in the power set of a finite
set. The first and last interior levels are attained on open intervals
touching 2 and 3 respectively, with no assertion about the values at
those endpoints.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny.Sequence.RankProfile

universe u

variable {S : Sequence.{u}} (P : S.RankProfile)

/-- The rational profile is constant throughout the open interval. -/
def ConstantOn (l r x : ℝ) : Prop :=
  ∀ q : ℚ, l < (q : ℝ) → (q : ℝ) < r → P.power q = x

theorem ConstantOn.regular {P : S.RankProfile} {l r x : ℝ}
    (h : P.ConstantOn l r x) {p : ℝ} (hl : l < p) (hr : p < r) : P.Regular p x := by
  constructor
  · intro a ha
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hr
    exact ⟨q, hq, ha.trans_eq (h q (hl.trans hq) hq').symm⟩
  intro b hb
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hl
  exact ⟨q, hq', (h q hq (hq'.trans hr)).trans_lt hb⟩

/-- Points at which local constancy fails, restricted to the open range. -/
def exceptional : Set ℝ :=
  {p | 2 < p ∧ p < 3 ∧ ¬ ∃ l r x : ℝ, l < p ∧ p < r ∧ P.ConstantOn l r x}

/-- Regular values already attained strictly to the left inside the range. -/
def earlier (p : ℝ) : Set ℝ :=
  {x | ∃ t : ℝ, 2 < t ∧ t < p ∧ P.Regular t x}

theorem distinguish_exceptional {p q : ℝ} (hp : p ∈ P.exceptional) (hpq : p < q) :
    P.earlier p ≠ P.earlier q := by
  obtain ⟨t, hpt, htq, ht⟩ := P.exists_regular_between hpq
  have hx : P.envelope t ∈ P.earlier q := ⟨t, hp.1.trans hpt, htq, ht⟩
  intro he
  rw [← he] at hx
  obtain ⟨s, _, hsp, hs⟩ := hx
  exact hp.2.2 ⟨s, t, _, hsp, hpt, fun _ h1 h2 => hs.between ht h1 h2⟩

theorem finite_exceptional (hrec : S.RecordBounds) : P.exceptional.Finite := by
  have hmap : Set.MapsTo P.earlier P.exceptional (𝒫 P.levels) := by
    intro p hp x hx
    obtain ⟨t, ht, htp, hr⟩ := hx
    exact ⟨t, ht, htp.trans hp.2.1, hr⟩
  apply Set.Finite.of_injOn hmap _ (P.finite_levels hrec).powerset
  intro p hp q hq he
  exact le_antisymm (le_of_not_gt (fun h => P.distinguish_exceptional hq h he.symm))
    (le_of_not_gt (fun h => P.distinguish_exceptional hp h he))

theorem levels_nonempty : P.levels.Nonempty := by
  obtain ⟨p, hp, hp', hx⟩ := P.exists_regular_between (by norm_num : (2 : ℝ) < 3)
  exact ⟨_, p, hp, hp', hx⟩

theorem power_sandwich {r : ℚ} (hr : (2 : ℝ) < r) (hr' : (r : ℝ) < 3)
    {x z : ℝ} (hmax : ∀ y ∈ P.levels, y ≤ x) (hmin : ∀ y ∈ P.levels, z ≤ y) :
    z ≤ P.power r ∧ P.power r ≤ x := by
  obtain ⟨p, hp, hpr, hl⟩ := P.exists_regular_between hr
  obtain ⟨q, hrq, hq, hu⟩ := P.exists_regular_between hr'
  exact ⟨(hmin _ ⟨q, hr.trans hrq, hq, hu⟩).trans (hu.le_power hrq),
    (hl.power_le hpr).trans (hmax _ ⟨p, hp, hpr.trans hr', hl⟩)⟩

/-- Extremal regular levels, including an entire first and last interval. -/
theorem endpoint_levels (hrec : S.RecordBounds) :
    ∃ p q x z : ℝ, 2 < p ∧ p < 3 ∧ 2 < q ∧ q < 3 ∧
      P.Regular p x ∧ P.Regular q z ∧ P.ConstantOn 2 p x ∧ P.ConstantOn q 3 z ∧
      (∀ r : ℚ, 2 < r → r < 3 → z ≤ P.power r ∧ P.power r ≤ x) := by
  obtain ⟨x, hx, hx'⟩ := Set.exists_max_image P.levels id (P.finite_levels hrec) P.levels_nonempty
  obtain ⟨z, hz, hz'⟩ := Set.exists_min_image P.levels id (P.finite_levels hrec) P.levels_nonempty
  obtain ⟨p, hp, hp', hxp⟩ := hx
  obtain ⟨q, hq, hq', hzq⟩ := hz
  refine ⟨p, q, x, z, hp, hp', hq, hq', hxp, hzq, ?_, ?_, ?_⟩
  · intro r hr hr'
    exact le_antisymm (P.power_sandwich hr (hr'.trans hp') hx' hz').2 (hxp.le_power hr')
  · intro r hr hr'
    exact le_antisymm (hzq.power_le hr) (P.power_sandwich (hq.trans hr) hr' hx' hz').1
  intro r hr hr'
  exact P.power_sandwich (by exact_mod_cast hr) (by exact_mod_cast hr') hx' hz'

/-- If case B is excluded, the first and last open intervals must differ.
The integer k concerns these two intervals. -/
theorem endpoint_drop (hb : CaseBExclusion.{u}) (hrec : S.RecordBounds) :
    ∃ p q x z : ℝ, ∃ k : ℕ,
      2 < p ∧ p < q ∧ q < 3 ∧ P.ConstantOn 2 p x ∧ P.ConstantOn q 3 z ∧
      0 < z ∧ z < x ∧ 2 ≤ k ∧ x = k * z := by
  obtain ⟨p, q, x, z, hp, _, _, hq, hxp, hzq, hl, hr, hs⟩ := P.endpoint_levels hrec
  have hne : x ≠ z := by
    intro he
    apply hb S hrec z
    intro r hr1 hr2
    obtain ⟨hlow, hupp⟩ := hs r hr1 hr2
    have heq := le_antisymm (hupp.trans_eq he) hlow
    rw [← heq]
    exact P.tendsto_power r
  have hlt : z < x := by
    obtain ⟨r, h1, h2⟩ := exists_between (by norm_num : (2 : ℚ) < 3)
    obtain ⟨h3, h4⟩ := hs r h1 h2
    exact lt_of_le_of_ne (h3.trans h4) (Ne.symm hne)
  have hpq : p < q := by
    by_contra! h
    have he := P.envelope_antitone h
    rw [hxp.envelope_eq, hzq.envelope_eq] at he
    exact not_lt_of_ge he hlt
  obtain ⟨k, hk, he⟩ := P.ratio_of_regular hrec hp.le hpq.le hq hxp hzq
  have hk' : 2 ≤ k := by
    by_contra! ht
    rw [show k = 1 by omega, Nat.cast_one, one_mul] at he
    exact hne he
  exact ⟨p, q, x, z, k, hp, hpq, hq, hl, hr,
    (P.terminal_pos hrec).trans_le (hzq.terminal_le hq), hlt, hk', he⟩

end Cerny.Sequence.RankProfile
