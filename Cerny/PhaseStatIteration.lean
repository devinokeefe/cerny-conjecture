module

public import Cerny.PhaseStatProduct
public import Cerny.RecordsIteration

/-!
# S2. Scalar iteration of minimum expected ranks

This is the argument of RecordsIteration specialized to the expected
ranks of the statistical game. The scalar recurrence, potential,
geometric time and square absorption are shared with that module.
-/

@[expose] public section

namespace Cerny.Stat.Game

open Cerny.RankGrowth

variable {ι σ : Type*} [Fintype σ] [DecidableEq σ] {A : DFA ι σ}
    {R : Finset σ} {M : Game A R} {L₀ : ℕ} (hcomp : M.Comparison L₀)
include hcomp

/-- S2.11. The shifted recurrence on the upper time interval. -/
theorem rank_tail {s H a h : ℕ} {U D : ℝ} (hH : 0 < H)
    (hu : U = M.r H / 2) (hd : D = M.r s - M.r H)
    (hsmall : 64 * D ≤ U)
    (hsa : s ≤ a) (hl : 2 * a + L₀ ≤ h) (hh : h ≤ H) :
    M.r (2 * a + L₀) - M.r h ≤
      4 * (M.r a - M.r (2 * a + L₀)) ^ 2 / U + 5 * D * h / H := by
  let L := 2 * a + L₀
  let d := M.r a - M.r L
  let B := 4 * d ^ 2 / U
  let F (t : ℕ) := M.r L - M.r t
  let W (t : ℕ) := F t - B
  have hu' : 0 < U := by rw [hu]; exact half_pos (M.pos H)
  have hal : a ≤ L := by unfold L; omega
  have hlh : L ≤ H := hl.trans hh
  have hsl : s ≤ L := hsa.trans hal
  have hd0 : 0 ≤ d := sub_nonneg.mpr (M.antitone hal)
  have hdle : d ≤ D := by
    rw [hd]
    exact sub_le_sub (M.antitone hsa) (M.antitone hlh)
  have hd' : 64 * d ≤ U :=
    (mul_le_mul_of_nonneg_left hdle (by norm_num)).trans hsmall
  have hB : 0 ≤ B := by unfold B; positivity
  have hbound (t : ℕ) (_ : L ≤ t) (ht : t ≤ H) : W t ≤ D := by
    rw [hd]
    exact (sub_le_self _ hB).trans (sub_le_sub (M.antitone hsl) (M.antitone ht))
  have hstep (t : ℕ) (_ : L ≤ t) (ht : 2 * t + L ≤ H) (_ : 0 < W t) :
      2 * U * W t - 16 * W t ^ 2 ≤ U * W (2 * t + L) := by
    have hz : 2 * U ≤ M.r t := by
      rw [hu]
      linarith only [M.antitone (show t ≤ H by omega)]
    have hf : 0 ≤ F (2 * t + L) := sub_nonneg.mpr (M.antitone (by omega))
    have hp : F t ≤ F (2 * t + L) - F t +
        2 / M.r t * (d + F (2 * t + L)) ^ 2 := by
      have he : d + F (2 * t + L) = M.r a - M.r (2 * t + L) := by
        unfold d F
        ring
      have he' : F (2 * t + L) - F t = M.r t - M.r (2 * t + L) := by
        unfold F
        ring
      rw [he, he']
      exact rank_product hcomp a t
    exact shift_recurrence hu' hd0 hd' (product_recurrence hu' hz hf hp)
  have hb := budget_bound hu' (hd0.trans hdle) hsmall hH W hbound hstep h hl hh
  change M.r L - M.r h ≤ B + _
  change M.r L - M.r h - B ≤ _ at hb
  linarith only [hb]

/-- S2.12. Expected-rank (2) with the original constants. -/
theorem rank_iteration {s H : ℕ} {U D : ℝ} (hH : 0 < H)
    (hu : U = M.r H / 2) (hd : D = M.r s - M.r H)
    (hsmall : 64 * D ≤ U) (i h : ℕ) (hl : time L₀ s i ≤ h) (hh : h ≤ H) :
    M.r (time L₀ s i) - M.r h ≤
      U / 8 * (8 * D / U) ^ (2 ^ i) + 10 * D * h / H := by
  have hu' : 0 < U := by rw [hu]; exact half_pos (M.pos H)
  have hd' : 0 ≤ D := by
    rw [hd]
    exact sub_nonneg.mpr (M.antitone ((le_time _ _ i).trans (hl.trans hh)))
  induction i generalizing h with
  | zero =>
    rw [time, pow_zero, pow_one]
    have he : U / 8 * (8 * D / U) = D := by field_simp
    rw [he]
    have hle : M.r s - M.r h ≤ D := by
      rw [hd]
      exact sub_le_sub_left (M.antitone hh) _
    exact hle.trans (le_add_of_nonneg_right (by positivity))
  | succ i ih =>
    let a := time L₀ s i
    let L := 2 * a + L₀
    let v := (8 * D / U) ^ (2 ^ i)
    let e := D * h / H
    let d := M.r a - M.r L
    have hal : a ≤ L := by unfold L; omega
    have hlh : L ≤ h := hl
    have hL := hlh.trans hh
    have hd0 : 0 ≤ d := sub_nonneg.mpr (M.antitone hal)
    have hdle : d ≤ D := by
      rw [hd]
      exact sub_le_sub (M.antitone (le_time _ _ i)) (M.antitone hL)
    have hs : 64 * d ≤ U :=
      (mul_le_mul_of_nonneg_left hdle (by norm_num)).trans hsmall
    have he : 0 ≤ e := by unfold e; positivity
    have hinput : d ≤ U / 8 * v + 10 * e := by
      have ht := ih L hal hL
      have hreal : (L : ℝ) ≤ h := by exact_mod_cast hlh
      have hle := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hreal (show 0 ≤ 10 * D by positivity)) (Nat.cast_nonneg H)
      apply ht.trans
      apply add_le_add le_rfl
      apply hle.trans_eq
      unfold e
      ring
    have hsq := absorb_square hu' hd0 hs he hinput
    have htail := rank_tail hcomp hH hu hd hsmall (le_time L₀ s i) hlh hh
    rw [time, pow_succ, pow_mul]
    change M.r L - M.r h ≤ U / 8 * v ^ 2 + _
    change M.r L - M.r h ≤ 4 * d ^ 2 / U + _ at htail
    apply htail.trans
    apply (add_le_add hsq le_rfl).trans_eq
    unfold e
    ring

end Cerny.Stat.Game
