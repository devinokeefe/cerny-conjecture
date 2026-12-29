module

public import Cerny.RecordsGrowth
public import Cerny.RecordsProduct
public import Cerny.RecordsPrice

/-!
# Part 1.5. Finite iteration of the rank product

Let L₀ be any comparison length for coefficient 1/2. At budgets
sᵢ = 2ⁱ(s+L₀)−L₀ the initial error is squared repeatedly. Only a linear
term in the final budget fraction remains. All constants here are explicit.
-/

@[expose] public section

namespace Cerny.RankGrowth

theorem product_recurrence {U d F F' z : ℝ} (hu : 0 < U) (hz : 2 * U ≤ z)
    (hf : 0 ≤ F') (hprod : F ≤ F' - F + 2 / z * (d + F') ^ 2) :
    2 * U * F - 2 * d ^ 2 - 8 * F ^ 2 ≤ U * F' := by
  by_cases hlarge : 2 * F ≤ F'
  · linarith only [mul_le_mul_of_nonneg_left hlarge hu.le, sq_nonneg d, sq_nonneg F]
  have hz' : 0 < z := by linarith only [hz, hu]
  have hsmall : 2 / z ≤ 1 / U := by
    rw [div_le_div_iff₀ hz' hu, one_mul]
    exact hz
  have hmul := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (d + F'))
  have hbound : 2 * F - F' ≤ 1 / U * (d + F') ^ 2 := by linarith only [hprod, hmul]
  have hsc := mul_le_mul_of_nonneg_left hbound hu.le
  rw [← mul_assoc U, mul_div_cancel₀ _ hu.ne'] at hsc
  linarith only [hsc, sq_nonneg (d - F'), pow_le_pow_left₀ hf (le_of_not_ge hlarge) 2]

/-- Budgets of the consecutive applications of the rank product. -/
def time (L₀ s : ℕ) : ℕ → ℕ
  | 0 => s
  | i + 1 => 2 * time L₀ s i + L₀

theorem time_add (L₀ s i : ℕ) : time L₀ s i + L₀ = 2 ^ i * (s + L₀) := by
  induction i with
  | zero => simp [time]
  | succ i ih =>
    rw [time, pow_succ', mul_assoc, ← ih]
    omega

theorem time_formula (L₀ s i : ℕ) : time L₀ s i = 2 ^ i * (s + L₀) - L₀ := by
  rw [← time_add]
  omega

theorem le_time (L₀ s i : ℕ) : s ≤ time L₀ s i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [time]; omega

end Cerny.RankGrowth

namespace DFA

open Cerny.RankGrowth

universe u v

variable {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ] (A : DFA α σ)

/-- Real-valued rank profile at integral budgets. -/
noncomputable def rankR (t : ℕ) : ℝ := (A.minRank t : ℝ)

theorem rankR_antitone : Antitone A.rankR := by
  intro s t h
  exact Nat.cast_le.mpr (A.minRank_antitone h)

theorem rankR_pos (t : ℕ) : 0 < A.rankR t := Nat.cast_pos.mpr (A.minRank_pos t)

theorem rankR_le_card (t : ℕ) : A.rankR t ≤ Fintype.card σ :=
  Nat.cast_le.mpr (A.minRank_le_card t)

namespace WordComparison

variable {A} {L₀ : ℕ} (hcomp : A.WordComparison L₀ (1 / 2))
include hcomp

theorem rank_tail {s H a h : ℕ} {U D : ℝ} (hH : 0 < H)
    (hu : U = A.rankR H / 2) (hd : D = A.rankR s - A.rankR H)
    (hsmall : 64 * D ≤ U)
    (hsa : s ≤ a) (hl : 2 * a + L₀ ≤ h) (hh : h ≤ H) :
    A.rankR (2 * a + L₀) - A.rankR h ≤
      4 * (A.rankR a - A.rankR (2 * a + L₀)) ^ 2 / U + 5 * D * h / H := by
  let L := 2 * a + L₀
  let d := A.rankR a - A.rankR L
  let B := 4 * d ^ 2 / U
  let F (t : ℕ) := A.rankR L - A.rankR t
  let W (t : ℕ) := F t - B
  have hu' : 0 < U := by rw [hu]; exact half_pos (A.rankR_pos H)
  have hal : a ≤ L := by unfold L; omega
  have hlh : L ≤ H := hl.trans hh
  have hsl : s ≤ L := hsa.trans hal
  have hd0 : 0 ≤ d := sub_nonneg.mpr (A.rankR_antitone hal)
  have hdle : d ≤ D := by
    rw [hd]
    exact sub_le_sub (A.rankR_antitone hsa) (A.rankR_antitone hlh)
  have hd' : 64 * d ≤ U :=
    (mul_le_mul_of_nonneg_left hdle (by norm_num)).trans hsmall
  have hB : 0 ≤ B := by unfold B; positivity
  have hbound (t : ℕ) (_ : L ≤ t) (ht : t ≤ H) : W t ≤ D := by
    rw [hd]
    exact (sub_le_self _ hB).trans (sub_le_sub (A.rankR_antitone hsl) (A.rankR_antitone ht))
  have hstep (t : ℕ) (_ : L ≤ t) (ht : 2 * t + L ≤ H) (_ : 0 < W t) :
      2 * U * W t - 16 * W t ^ 2 ≤ U * W (2 * t + L) := by
    have hz : 2 * U ≤ A.rankR t := by
      rw [hu]
      linarith only [A.rankR_antitone (show t ≤ H by omega)]
    have hf : 0 ≤ F (2 * t + L) := sub_nonneg.mpr (A.rankR_antitone (by omega))
    have hp : F t ≤ F (2 * t + L) - F t +
        2 / A.rankR t * (d + F (2 * t + L)) ^ 2 := by
      have he : d + F (2 * t + L) = A.rankR a - A.rankR (2 * t + L) := by
        unfold d F
        ring
      have he' : F (2 * t + L) - F t = A.rankR t - A.rankR (2 * t + L) := by
        unfold F
        ring
      rw [he, he']
      exact hcomp.rank_product a t
    exact shift_recurrence hu' hd0 hd' (product_recurrence hu' hz hf hp)
  have hb := budget_bound hu' (hd0.trans hdle) hsmall hH W hbound hstep h hl hh
  change A.rankR L - A.rankR h ≤ B + _
  change A.rankR L - A.rankR h - B ≤ _ at hb
  linarith only [hb]

/-- The finite iteration with the original constants. -/
theorem rank_iteration {s H : ℕ} {U D : ℝ} (hH : 0 < H)
    (hu : U = A.rankR H / 2) (hd : D = A.rankR s - A.rankR H)
    (hsmall : 64 * D ≤ U) (i h : ℕ) (hl : time L₀ s i ≤ h) (hh : h ≤ H) :
    A.rankR (time L₀ s i) - A.rankR h ≤
      U / 8 * (8 * D / U) ^ (2 ^ i) + 10 * D * h / H := by
  have hu' : 0 < U := by rw [hu]; exact half_pos (A.rankR_pos H)
  have hd' : 0 ≤ D := by
    rw [hd]
    exact sub_nonneg.mpr (A.rankR_antitone ((le_time _ _ i).trans (hl.trans hh)))
  induction i generalizing h with
  | zero =>
    rw [time, pow_zero, pow_one]
    have he : U / 8 * (8 * D / U) = D := by field_simp
    rw [he]
    have hle : A.rankR s - A.rankR h ≤ D := by
      rw [hd]
      exact sub_le_sub_left (A.rankR_antitone hh) _
    exact hle.trans (le_add_of_nonneg_right (by positivity))
  | succ i ih =>
    let a := time L₀ s i
    let L := 2 * a + L₀
    let v := (8 * D / U) ^ (2 ^ i)
    let e := D * h / H
    let d := A.rankR a - A.rankR L
    have hal : a ≤ L := by unfold L; omega
    have hlh : L ≤ h := hl
    have hL := hlh.trans hh
    have hd0 : 0 ≤ d := sub_nonneg.mpr (A.rankR_antitone hal)
    have hdle : d ≤ D := by
      rw [hd]
      exact sub_le_sub (A.rankR_antitone (le_time _ _ i)) (A.rankR_antitone hL)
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
    have htail := hcomp.rank_tail hH hu hd hsmall (le_time L₀ s i) hlh hh
    rw [time, pow_succ, pow_mul]
    change A.rankR L - A.rankR h ≤ U / 8 * v ^ 2 + _
    change A.rankR L - A.rankR h ≤ 4 * d ^ 2 / U + _ at htail
    apply htail.trans
    apply (add_le_add hsq le_rfl).trans_eq
    unfold e
    ring

end WordComparison

end DFA
