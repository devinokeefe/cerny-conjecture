module

public import Cerny.RowanRaw

/-!
# Rowan. Explicit integer multiplier across the quadratic boundary
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan.First

open Stat Filter
open scoped Topology

universe u

variable {S : Sequence.{u}} {x y ξ Q : ℝ} {w : (i : ℕ) → List (S.Letter i)}
    (f : First S x ξ)

theorem loss_zero (hξ : 0 < ξ) :
    Tendsto (fun i => (f.d i:ℝ) / S.n i) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => 1 / (S.n i:ℝ)^ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hξ).comp S.size_tendsto)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [f.ready] with i hi
  have hn := S.real_size_pos i
  rw [div_le_div_iff₀ hn (by positivity), one_mul]
  exact hi.2.2.1.trans (Nat.cast_le.mpr
    (((S.A i).rank_le_card (f.a i)).trans_eq (Fintype.card_fin _)))

theorem mix_zero : Tendsto f.ρ atTop (𝓝 0) := by
  have ht : Tendsto (fun i => 1 / (S.n i:ℝ)^4) atTop (𝓝 0) :=
    by
      have hh : Tendsto (fun i => (S.n i:ℝ)^4) atTop atTop := by
        simpa only [Real.rpow_natCast, Function.comp_def] using
          (tendsto_rpow_atTop (by norm_num : 0 < ((4:ℕ):ℝ))).comp S.size_tendsto
      exact tendsto_const_nhds.div_atTop hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact f.ready.mono fun _ h => h.1.nonneg
  filter_upwards [f.ready] with i hi
  exact (le_div_iff₀ (pow_pos (S.real_size_pos i) _)).mpr hi.2.2.2

include f

theorem integer (hx : 0 < x) (hξ : 0 < ξ) (hy : 0 < y) (hQ : 2-10*ξ < Q)
    (hw : S.InteriorPrice Q w)
    (hd : Tendsto (fun i => S.wordDensity i (w i)) atTop (𝓝 y))
    (hl : Tendsto (fun i => ((w i).length : ℝ) / (S.n i:ℝ)^Q) atTop (𝓝 0)) :
    ∃ k : ℕ, 1 ≤ k ∧ x = k*y :=
  integer_raw hx hy hQ f.density
    (f.ready.mono fun _ hi => ⟨hi.1, hi.2.1⟩) (f.loss_zero hξ) f.mix_zero hw hd hl

theorem multiple (D : S.ProfileDrop) (hx : 0 < x) (hξ : 0 < ξ) :
    ∃ j : ℕ, 1 ≤ j ∧ x = j*D.x ∧ x = (j*D.k:ℕ)*D.z := by
  obtain ⟨q, hq, hq'⟩ := exists_between D.left_lt
  obtain ⟨a, ha⟩ := S.exists_interior_price q
  obtain ⟨hd, hl⟩ := D.first.interior_chart D.record le_rfl
    (D.ordered.trans D.right_lt).le hq hq' ha
  obtain ⟨j, hj, he⟩ := f.integer hx hξ (D.pos.trans D.drop)
    (by linarith only [hξ, hq]) ha hd (hl q hq)
  refine ⟨j, hj, he, ?_⟩
  rw [he, D.multiple, Nat.cast_mul, mul_assoc]

end Cerny.Rowan.First
