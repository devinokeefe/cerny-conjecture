module

public import Cerny.S2Floor
public import Cerny.CorrectionIntegerLower
public import Cerny.CorrectionScaleCommon

/-!
# S2. Uniformity over the marginal error and selector exponent
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Cerny.Stat

universe u

variable {S : Sequence.{u}} {α δ x h P c D : ℝ} {F : Family S α δ x} {j : ℕ}

/-- P, c and D are fixed before choosing the two accuracy parameters. -/
structure Coverage (F : Family S α δ x) (j : ℕ) (P c D : ℝ) : Prop where
  index : 1 ≤ j
  price : 1 ≤ P
  pair : 0 < c
  degree : 0 < D
  masks : ∀ ε η : ℝ, 0 < ε → 0 < η →
    ∀ᶠ i in atTop, Nonempty (Mask (F.chart i) j P c D ε η)

namespace Coverage

variable (g : Coverage F j P c D)

include g

/-- S2.32. One vanishing tolerance works simultaneously for the
marginal and the length of the selector. -/
theorem diagonal :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ (∀ i, 0 < e i) ∧
      ∀ᶠ i in atTop, e i ≤ (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) / 2 ∧
        Nonempty (Mask (F.chart i) j P c D (e i) (e i)) := by
  let a := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have ha (k : ℕ) : 0 < a k := by unfold a; positivity
  obtain ⟨f, hf, ht⟩ := Scale.diagonal_tail (P := fun k i =>
      Nonempty (Mask (F.chart i) j P c D (a k) (a k)))
    (fun k => g.masks _ _ (ha k) (ha k))
  have hz : Tendsto (a ∘ f) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hf
  have hj : 0 < (j : ℝ) := by exact_mod_cast g.index
  have hg := half_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hj
    (show (j : ℝ) < (j : ℝ) + 1 by linarith)))
  exact ⟨_, hz, fun i => ha (f i), (hz.eventually (ge_mem_nhds hg)).and ht⟩

/-- S2.33. The case j=1 would give a rapid chart with marginals at least
three quarters. This contradicts the local physical rank drop. -/
theorem two (z : F.Physical h) (hh : h < 3) : 2 ≤ j := by
  have hj := g.index
  by_contra! hsmall
  obtain rfl : j = 1 := by omega
  obtain ⟨ζ, β, hz, hb, hr⟩ := F.bounds
  have hp := zero_le_one.trans g.price
  obtain ⟨γ, hγ, hdrop⟩ := Scale.integer_lower.{u} hz hb z.power hh hp
  obtain ⟨i, ⟨hc, hs, hcls, ht⟩, hd, ⟨w⟩⟩ :=
    (hr.and ((S.grows.eventually hdrop).and
      (g.masks (1/4) γ (by norm_num) hγ))).exists
  let := S.finite i
  apply hd _ (S.A i) hc hs hcls ht w.z w.short w.Ω w.law w.sets
  · intro x hx
    exact le_trans (by norm_num) (w.evidence.single x hx)
  · intro v hv
    apply w.charge
    rw [z.duration]
    omega

end Coverage

end Cerny.Stat
