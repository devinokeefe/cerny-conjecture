module

public import Cerny.CorrectionScaleFirst
public import Mathlib.Data.Nat.Find

/-!
# S1. One common early chart

A diagonal choice of grid tolerances on the whole sequence avoids
choosing chart words again at later observation times.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Cerny.Scale

universe u

/-- Take the last of the first j auxiliary estimates whose threshold
has been reached. The estimate number tends to infinity along all j. -/
theorem diagonal_tail {P : ℕ → ℕ → Prop} (h : ∀ k : ℕ, ∀ᶠ j in atTop, P k j) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ᶠ j in atTop, P (f j) j := by
  choose N hN using fun k => eventually_atTop.mp (h k)
  let f := fun j => Nat.findGreatest (fun k => N k ≤ j) j
  refine ⟨f, tendsto_atTop.mpr ?_, ?_⟩
  · intro k
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (N k)] with j hj hkj
    exact Nat.le_findGreatest (P := fun i => N i ≤ j) hj hkj
  filter_upwards [eventually_ge_atTop (N 0)] with j hj
  exact hN (f j) j (Nat.findGreatest_spec (P := fun i => N i ≤ j) (Nat.zero_le j) hj)

variable {S : Sequence.{u}} {D : S.ProfileDrop} {ρ : ℝ}

/-- The chart leaves room for a logarithmic number of route comparisons. -/
structure Routed {S : Sequence.{u}} (D : S.ProfileDrop)
    (q : (j : ℕ) → Point (S.Letter j)) (ρ : ℝ) : Prop extends Common D q ρ where
  route : ∀ᶠ j in atTop, 13 * Nat.clog 2 (S.n j) * (S.n j)^2 ≤ (q j).T

theorem Anchor.routed (z : Anchor D ρ) :
    ∃ q : (j : ℕ) → Point (S.Letter j), Routed D q ρ := by
  classical
  let ε := fun k : ℕ => 1 / ((k:ℝ) + 1)
  let P := fun k j (u : Point (S.Letter j)) => u.Good (S.A j) ρ ∧
    u.H ≤ powerBudget (S.n j) (2 + ε k) ∧ |S.density j (u.s 0) - D.x| < ε k ∧
    13 * Nat.clog 2 (S.n j) * (S.n j)^2 ≤ u.T
  have ha (k : ℕ) : ∀ᶠ j in atTop, ∃ u, P k j u :=
    z.approx (show 0 < ε k by unfold ε; positivity)
  obtain ⟨f, hf, hdiag⟩ := diagonal_tail (P := fun k j => ∃ u, P k j u) ha
  let q := fun j => if h : ∃ u, P (f j) j u then h.choose else
    (⟨[], fun _ => 0, 0, 0, 0, 0⟩ : Point (S.Letter j))
  have hq : ∀ᶠ j in atTop, P (f j) j (q j) := by
    filter_upwards [hdiag] with j hj
    simp only [q, dite_eq_left hj]
    exact hj.choose_spec
  have ht : Tendsto (fun j => ε (f j)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hf
  refine ⟨q, ⟨z.positive, hq.mono (fun j hj => hj.1), ?_, Metric.tendsto_nhds.mpr ?_⟩,
    hq.mono (fun j hj => hj.2.2.2)⟩
  · intro h hh
    filter_upwards [hq, ht.eventually (gt_mem_nhds (sub_pos.mpr hh))] with j hj he
    exact hj.2.1.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (S.real_size_one j) (by linarith only [he])))
  intro δ hδ
  filter_upwards [hq, ht.eventually (gt_mem_nhds hδ)] with j hj he
  rw [Real.dist_eq]
  exact hj.2.2.1.trans he

/-- S1. One family of return charts, valid before the choice of any
fixed interior observation powers. -/
theorem exists_common (D : S.ProfileDrop) (localDrop : Local.Drop.{u}) :
    ∃ ρ : ℝ, ∃ q : (j : ℕ) → Point (S.Letter j), Common D q ρ := by
  obtain ⟨ρ, hz⟩ := exists_anchor D localDrop
  obtain ⟨q, hq⟩ := hz.routed
  exact ⟨ρ, q, hq.toCommon⟩

theorem exists_routed (D : S.ProfileDrop) (localDrop : Local.Drop.{u}) :
    ∃ ρ : ℝ, ∃ q : (j : ℕ) → Point (S.Letter j), Routed D q ρ := by
  obtain ⟨ρ, hz⟩ := exists_anchor D localDrop
  exact ⟨ρ, hz.routed⟩

end Cerny.Scale
