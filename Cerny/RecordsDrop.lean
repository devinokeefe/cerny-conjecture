module

public import Cerny.RecordsFibre
public import Cerny.RecordsFlat
public import Cerny.RecordsInteriorLimit

/-!
# Part 1, R1–R3. Data at a drop in the rank profile

The implication is conditional on exclusion of the flat profile. All
objects below use one sequence of strict records. Prices on the first
and last plateau can be selected after the sequence, the two intervals,
their limiting densities, the integer quotient and the terminal price.
The deterministic append, prepend and competitor bounds follow from
PriceMinimizer.loss_append, loss_prepend and loss_rank respectively.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny

universe u

namespace Sequence

/-- A strict-record sequence with distinct first and last plateau values. -/
structure ProfileDrop (S : Sequence.{u}) where
  record : S.RecordBounds
  ζ : ℝ
  ζ_pos : 0 < ζ
  strict : ∀ i, (S.A i).StrictRecord ζ ∧
    ζ * (S.n i : ℝ) ^ 3 ≤ ((S.A i).resetThreshold : ℝ)
  profile : S.RankProfile
  p : ℝ
  q : ℝ
  x : ℝ
  z : ℝ
  k : ℕ
  left_lt : 2 < p
  ordered : p < q
  right_lt : q < 3
  first : profile.ConstantOn 2 p x
  last : profile.ConstantOn q 3 z
  pos : 0 < z
  drop : z < x
  two_le : 2 ≤ k
  multiple : x = k * z
  C : ℝ
  C_ge : 1 ≤ C
  terminalWord : (i : ℕ) → List (S.Letter i)
  terminalPrice : ∀ i, (S.A i).PriceMinimizer (C / (S.n i : ℝ) ^ 2) (terminalWord i)
  terminalCost : S.Subcubic (fun i => (terminalWord i).length)
  terminalRank :
    Tendsto (fun i => S.wordDensity i (terminalWord i)) atTop (𝓝 profile.terminal)

namespace ProfileDrop

variable {S : Sequence.{u}} (D : S.ProfileDrop)

/-- The rightmost interior density bounds the terminal density from above.
The proof does not require equality. -/
theorem terminal_bounds : 2 * D.ζ ≤ D.profile.terminal ∧ D.profile.terminal ≤ D.z := by
  obtain ⟨r, hr, hr'⟩ := exists_between D.right_lt
  exact ⟨D.profile.terminal_ge_of_threshold (Eventually.of_forall
    fun i => ⟨(D.strict i).1.sync, (D.strict i).2⟩), (D.last.regular hr hr').terminal_le hr'⟩

/-- Every choice of global minimizers at these prices has the same
asymptotic ranks, ratio and length bounds. -/
theorem charts {Q₀ Q₁ : ℝ} (h₀ : 2 < Q₀) (h₀' : Q₀ < D.p)
    (h₁ : D.q < Q₁) (h₁' : Q₁ < 3)
    {B w : (i : ℕ) → List (S.Letter i)}
    (hB : S.InteriorPrice Q₀ B) (hw : S.InteriorPrice Q₁ w) :
    Tendsto (fun i => S.wordDensity i (B i)) atTop (𝓝 D.x) ∧
    Tendsto (fun i => S.wordDensity i (w i)) atTop (𝓝 D.z) ∧
    Tendsto (fun i => ((S.A i).rank (B i) : ℝ) / (S.A i).rank (w i))
      atTop (𝓝 (D.k : ℝ)) ∧
    (∀ p₀ : ℝ, 2 < p₀ →
      Tendsto (fun i => ((B i).length : ℝ) / (S.n i : ℝ) ^ p₀) atTop (𝓝 0)) ∧
    (∀ p₁ : ℝ, D.q < p₁ →
      Tendsto (fun i => ((w i).length : ℝ) / (S.n i : ℝ) ^ p₁) atTop (𝓝 0)) := by
  obtain ⟨hm, hlen⟩ := D.first.interior_chart D.record le_rfl
    (D.ordered.trans D.right_lt).le h₀ h₀' hB
  obtain ⟨hr, hlen'⟩ := D.last.interior_chart D.record
    (D.left_lt.trans D.ordered).le le_rfl h₁ h₁' hw
  refine ⟨hm, hr, ?_, hlen, hlen'⟩
  have hratio := hm.div hr D.pos.ne'
  rw [D.multiple, mul_div_cancel_right₀ _ D.pos.ne'] at hratio
  apply hratio.congr'
  filter_upwards with i
  exact div_div_div_cancel_right₀ (S.real_size_pos i).ne' _ _

end ProfileDrop

end Sequence

/-- R1–R3 combined. A failure of the uniform target together with a
flat-profile exclusion leaves a drop with a fixed terminal price. -/
theorem exists_profile_drop (h : ¬ UniformSubcubic.{u}) (hb : CaseBExclusion.{u}) :
    ∃ S : Sequence.{u}, Nonempty S.ProfileDrop := by
  obtain ⟨S, ζ, hζ, hs, hrec⟩ := strict_record_sequence h
  obtain ⟨φ, hφ, ⟨P⟩⟩ := S.exists_rank_profile
  have hrec' := hrec.subseq hφ
  obtain ⟨p, q, x, z, k, hp, hpq, hq, hl, hr, hz, hd, hk, he⟩ :=
    P.endpoint_drop hb hrec'
  obtain ⟨C, hC, w, hw, ht, hlim⟩ := P.exists_fixed_price hrec'
  exact ⟨_, ⟨⟨hrec', ζ, hζ, fun i => hs (φ i), P, p, q, x, z, k, hp, hpq, hq, hl, hr,
    hz, hd, hk, he, C, hC, w, hw, ht, hlim⟩⟩⟩

/-- The same implication with the finite priced exclusion as hypothesis. -/
theorem exists_profile_drop_of_priced (h : ¬ UniformSubcubic.{u}) (hp : PricedExclusion.{u}) :
    ∃ S : Sequence.{u}, Nonempty S.ProfileDrop :=
  exists_profile_drop h (caseBExclusion_of_pricedExclusion hp)

end Cerny
