module

public import Cerny.RecordsGrid
public import Cerny.RecordsDrop

/-!
# S1. Data of a common return chart

The chart and its reference time H are chosen once for each size.
The same data are then tested at every fixed interior exponent.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Cerny.Scale

universe u

/-- One choice of the physical chart and the auxiliary grid. -/
structure Point (ι : Type u) where
  B : List ι
  s : ℕ → ℕ
  k : ℕ
  i : ℕ
  H : ℕ
  T : ℕ
  deriving Inhabited

namespace Point

variable {ι : Type u} {n : ℕ}

structure Good (q : Point ι) (A : DFA ι (Fin n)) (ρ : ℝ) : Prop where
  select : RankGrowth.Selected A q.s q.k q.i q.H q.T q.B
  short : q.T ≤ q.H
  base : n^2 ≤ q.s 0
  large : 3 ≤ 2^q.i
  gain : (n:ℝ)^ρ ≤ A.rankR q.T - A.rankR q.H
  room : 20 ≤ A.rankR q.T - A.rankR q.H

variable {q : Point ι} {A : DFA ι (Fin n)} {ρ : ℝ} (g : q.Good A ρ)

include g

theorem Good.quadratic : n^2 ≤ q.T := g.base.trans g.select.left
theorem Good.duration : q.B.length ≤ q.H := g.select.short.trans g.short

/-- The short return window fits the error controlled by the chosen cut. -/
theorem Good.early :
    10 * (A.rankR q.T - A.rankR (3 * q.T)) ≤ A.rankR q.T - A.rankR q.H := by
  have hb := Nat.mul_le_mul g.large (Nat.le_add_right q.T (n^2))
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (A.rankR_antitone hb) _)
    (by norm_num : (0:ℝ) ≤ 10)).trans g.select.excess

end Point

/-- A single family of choices on the whole sequence, before varying
the exponents at which its losses are measured. -/
structure Common {S : Sequence.{u}} (D : S.ProfileDrop)
    (q : (j : ℕ) → Point (S.Letter j)) (ρ : ℝ) : Prop where
  positive : 0 < ρ
  good : ∀ᶠ j in atTop, (q j).Good (S.A j) ρ
  short : ∀ h : ℝ, 2 < h → ∀ᶠ j in atTop, (q j).H ≤ powerBudget (S.n j) h
  density : Tendsto (fun j => S.density j ((q j).s 0)) atTop (𝓝 D.x)

namespace Common

variable {S : Sequence.{u}} {D : S.ProfileDrop}
    {q : (j : ℕ) → Point (S.Letter j)} {ρ : ℝ} (c : Common D q ρ)

include c

theorem small {h : ℝ} (hl : 2 < h) (hr : h < D.p) :
    ∀ᶠ j in atTop, 64 * ((S.A j).rankR ((q j).s 0) -
      (S.A j).rankR (powerBudget (S.n j) h)) ≤
      (S.A j).rankR (powerBudget (S.n j) h) / 2 := by
  have hp := (D.first.regular hl hr).tendsto_budget
  have hx := D.pos.trans D.drop
  have hg := ((c.density.sub hp).const_mul 128).eventually_lt hp (by linarith only [hx])
  filter_upwards [hg] with j hj
  change 128 * (S.density j ((q j).s 0) - S.density j (powerBudget (S.n j) h)) <
    S.density j (powerBudget (S.n j) h) at hj
  unfold Sequence.density at hj
  rw [← sub_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right (S.real_size_pos j)] at hj
  linarith only [hj]

end Common

end Cerny.Scale
