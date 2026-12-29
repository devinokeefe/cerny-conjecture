module

public import Cerny.CorrectionScalePoint
public import Cerny.CorrectionScaleGeometry

/-!
# S1. A common power supplied by the local rank theorem

We use the same drop exponent ρ for every sufficiently small positive h.
The final grid point has integer length t with 3t at most the horizon,
which is more than the local theorem requires.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Cerny.Scale

universe u

variable {S : Sequence.{u}} (D : S.ProfileDrop)

/-- The rank loss is large uniformly at the last position of each grid. -/
structure Anchor (ρ : ℝ) : Prop where
  positive : 0 < ρ
  gap : ∀ h : ℝ, 0 < h → h ≤ ρ → 2 + h < D.p →
    ∀ᶠ j in atTop, ∀ t : ℕ, 3 * t ≤ powerBudget (S.n j) (2+h) →
      (S.n j : ℝ)^ρ < (S.A j).rankR t - (S.A j).rankR (powerBudget (S.n j) (2+h))

theorem exists_anchor (localDrop : Local.Drop.{u}) : ∃ ρ : ℝ, Anchor D ρ := by
  have hx := D.pos.trans D.drop
  obtain ⟨_, β, _, hβ, hrec⟩ := D.record
  obtain ⟨ρ, hρ, n₀, hdrop⟩ := localDrop (D.x/2) β (half_pos hx) hβ
  refine ⟨ρ, hρ, ?_⟩
  intro h hh hr hp
  have hlim := (D.first.regular (show 2 < 2 + h by linarith only [hh]) hp).tendsto_budget
  filter_upwards [hrec, hlim.eventually (lt_mem_nhds (half_lt_self hx)),
    S.grows.eventually (eventually_ge_atTop n₀)] with j hj hd hn
  intro t ht
  let _ : Fintype (S.Letter j) := S.finite j
  have h₁ := S.real_size_one j
  have hs : 3 * (t:ℝ) ≤ (S.n j:ℝ)^(2+h) := by
    have hu : ((3*t:ℕ):ℝ) ≤ (powerBudget (S.n j) (2+h):ℝ) := Nat.cast_le.mpr ht
    push_cast at hu
    exact hu.trans (Nat.floor_le (by positivity))
  have hz : (S.n j:ℝ)^(-ρ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ (neg_nonpos.mpr hρ.le)
  have he := hdrop (S.n j) hn (S.Letter j) (S.A j) hj.1 hj.2.1 hj.2.2.1
    t ((S.n j:ℝ)^(2+h))
    (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [hρ, hh])) (Nat.cast_nonneg _)
    ((show (t:ℝ) ≤ (S.n j:ℝ)^(2+h) by linarith only [hs, Nat.cast_nonneg (α := ℝ) t]).trans
      (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [hr])))
    ((mul_le_mul_of_nonneg_right (show 2 + (S.n j:ℝ)^(-ρ) ≤ 3 by linarith only [hz])
      (Nat.cast_nonneg t)).trans hs)
    ((lt_div_iff₀ (S.real_size_pos j)).mp hd).le
  rw [Nat.floor_natCast] at he
  exact he

/-- All admissible lower and upper powers have a small relative rank gap. -/
theorem band_gap {b h : ℝ} (hb : 0 < b) (hbh : b < h) (hp : 2+h < D.p) :
    ∀ᶠ j in atTop, 64 * ((S.A j).rankR (powerBudget (S.n j) (2+b)) -
      (S.A j).rankR (powerBudget (S.n j) (2+h))) ≤
      (S.A j).rankR (powerBudget (S.n j) (2+h)) / 2 := by
  have hs := (D.first.regular (show 2 < 2+b by linarith only [hb])
    (show 2+b < D.p by linarith only [hbh, hp])).tendsto_budget
  have ht := (D.first.regular (show 2 < 2+h by linarith only [hb, hbh]) hp).tendsto_budget
  have he := ((hs.sub ht).const_mul 128).eventually_lt ht (by linarith only [D.pos, D.drop])
  filter_upwards [he] with j hj
  change 128 * (S.density j (powerBudget (S.n j) (2+b)) -
    S.density j (powerBudget (S.n j) (2+h))) < S.density j (powerBudget (S.n j) (2+h)) at hj
  unfold Sequence.density at hj
  rw [← sub_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right (S.real_size_pos j)] at hj
  linarith only [hj]

end Cerny.Scale
