module

public import Cerny.PhaseStatIteration
public import Cerny.PhaseStatOptimal
public import Cerny.PhaseStatLegal

/-!
# S2. Scalar price estimate for deterministic lists

The optimization variable is a deterministic command list.
The only comparisons of expected rank are made at fixed integer charges.
-/

@[expose] public section

namespace Cerny.Stat.Program.Optimal

open Cerny.RankGrowth

variable {ι σ : Type*} [Finite ι] [Fintype σ] [DecidableEq σ] {A : DFA ι σ}
    {R : Finset σ} {M : Program A R} {p : ℝ} {S : List (List ι)}
    (hopt : M.Optimal p S)

include hopt

/-- S2.21. Absorb the linear error at the actual optimal charge. -/
theorem iterated_price {s H L₀ : ℕ} {U D : ℝ} (hcomp : M.game.Comparison L₀)
    (hp : 0 ≤ p) (hH : 0 < H) (hshort : (charge M.b S) ≤ H)
    (hu : U = M.game.r H / 2) (hd : D = M.game.r s - M.game.r H)
    (hs : s ≤ H) (hsmall : 64 * D ≤ U) (habsorb : 20 * D ≤ p * H) (i : ℕ) :
    p * (charge M.b S) ≤ 2 * p * time L₀ s i + U / 4 * (8 * D / U) ^ (2 ^ i) := by
  have hu' : 0 < U := by rw [hu]; exact half_pos (M.game.pos H)
  have hd' : 0 ≤ D := by rw [hd]; exact sub_nonneg.mpr (M.game.antitone hs)
  have hh : (0 : ℝ) < H := by exact_mod_cast hH
  let t := time L₀ s i
  have hm : M.game.r (charge M.b S) + p * (charge M.b S) ≤ M.game.r t + p * t := by
    have h := hopt.compare hp t
    rw [hopt.rank_eq hp] at h
    exact h
  rcases le_total t (charge M.b S) with hlt | hlt
  · have hb := Game.rank_iteration hcomp hH hu hd hsmall i (charge M.b S) hlt hshort
    have hc : 10 * D * (charge M.b S) / H ≤ p * (charge M.b S) / 2 := by
      rw [div_le_iff₀ hh]
      linarith only [mul_le_mul_of_nonneg_right habsorb (Nat.cast_nonneg (charge M.b S))]
    unfold t at hm
    linarith only [hb, hc, hm]
  have hle : ((charge M.b S) : ℝ) ≤ t := by exact_mod_cast hlt
  have hnonneg : 0 ≤ U / 4 * (8 * D / U) ^ (2 ^ i) := by positivity
  have hbase : 0 ≤ p * (t : ℝ) := by positivity
  change p * (charge M.b S) ≤ 2 * p * t + _
  linarith only [hnonneg, hbase, mul_le_mul_of_nonneg_left hle hp]

end Cerny.Stat.Program.Optimal
