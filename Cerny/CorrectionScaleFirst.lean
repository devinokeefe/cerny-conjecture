module

public import Cerny.CorrectionScaleAnchor
public import Cerny.RecordsChoose
public import Cerny.RecordsRouteTime

/-!
# S1. Choosing one chart on a prescribed small exponent interval

The choice is uniform on the tail of the original sequence at each
fixed tolerance. The power ρ remains fixed while this tolerance varies.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Cerny.Scale

universe u

variable {S : Sequence.{u}} {D : S.ProfileDrop} {ρ : ℝ}

theorem Anchor.approx (z : Anchor D ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ q : Point (S.Letter j), q.Good (S.A j) ρ ∧
      q.H ≤ powerBudget (S.n j) (2+ε) ∧ |S.density j (q.s 0) - D.x| < ε ∧
      13 * Nat.clog 2 (S.n j) * (S.n j)^2 ≤ q.T := by
  obtain ⟨h, hh, hm⟩ := exists_between
    (show 0 < min (min ρ ε) (D.p - 2) from
      lt_min (lt_min z.positive hε) (sub_pos.mpr D.left_lt))
  obtain ⟨⟨hr, he⟩, hp⟩ := (show (h < ρ ∧ h < ε) ∧ 2+h < D.p by
    obtain ⟨hu, hp⟩ := lt_min_iff.mp hm
    exact ⟨lt_min_iff.mp hu, by linarith only [hp]⟩)
  obtain ⟨a, b, k, hb, hbh, hgrid⟩ := eventually_geometry.{u} hh
  have hl := (D.first.regular (show 2 < 2+b by linarith only [hb])
    (show 2+b < D.p by linarith only [hp, hbh])).tendsto_budget
  have ht := (tendsto_rpow_atTop z.positive).comp S.size_tendsto
  filter_upwards [z.gap h hh hr.le hp, band_gap D hb hbh hp, S.grows.eventually hgrid,
    ht.eventually (eventually_ge_atTop 20), (Metric.tendsto_nhds.mp hl ε hε),
    S.grows.eventually (eventually_route_short hb)]
    with j hgain hrelative hgeom hlarge hclose hroute
  obtain ⟨i, hwidth, hg⟩ := hgeom
  have hloss := hgain _ hwidth
  have g := hg (S.A j) (hlarge.trans hloss.le) (by rwa [times_zero])
  obtain ⟨T, B, hsel⟩ := g.choose (D.strict j).1.connected
  have hu := hloss.le.trans hsel.gain
  have ht' := hsel.right.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans hwidth)
  refine ⟨⟨B, times (S.n j) a b, k, i, powerBudget (S.n j) (2+h), T⟩,
    ⟨hsel, ht', g.base, g.large, hu, hlarge.trans hu⟩, ?_, ?_, ?_⟩
  · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (S.real_size_one j)
      (add_le_add le_rfl he.le))
  · simpa only [times_zero, Real.dist_eq] using hclose
  · exact (show 13 * Nat.clog 2 (S.n j) * (S.n j)^2 ≤ times (S.n j) a b 0 by
      rwa [times_zero]).trans hsel.left

end Cerny.Scale
