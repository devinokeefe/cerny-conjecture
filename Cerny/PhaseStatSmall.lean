module

public import Cerny.PhaseStatFamily

/-!
# S2. Fractional loss bounds for any full chart sequence
-/

@[expose] public section

open Filter
open scoped Topology

namespace Cerny.Stat.Family

universe u

variable {S : Sequence.{u}} {α δ x : ℝ} (F : Family S α δ x)

theorem loss :
    Tendsto (fun i => ((F.chart i).d : ℝ) / S.n i) atTop (𝓝 0) := by
  have hinv : Tendsto (fun i => 1 / (S.n i : ℝ) ^ δ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop F.room).comp S.size_tendsto)
  apply squeeze_zero (fun _ => by positivity) _ hinv
  intro i
  have hn := S.real_size_pos i
  apply (div_le_div_of_nonneg_right (F.chart i).f.upper hn.le).trans_eq
  rw [Real.rpow_sub hn, Real.rpow_one]
  field_simp

theorem early :
    Tendsto (fun i => ((F.chart i).d₀ : ℝ) / S.n i) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) _ F.loss
  intro i
  have h := (F.chart i).f.relative
  have h1 : (S.n i : ℝ) ^ (-δ) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (S.real_size_one i) (neg_nonpos.mpr F.room.le)
  apply div_le_div_of_nonneg_right _ (S.real_size_pos i).le
  linarith only [h, Nat.cast_nonneg (α := ℝ) (F.chart i).d₀,
    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (F.chart i).d)]

end Cerny.Stat.Family
