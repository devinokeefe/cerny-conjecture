module

public import Cerny.RecordsRouteTime
public import Cerny.ChartCompare

/-!
# S1. A single route mixer for every strongly connected DFA

Each independent random route has length at most n. Its transition
kernel has a common lower bound 1/n² at each coordinate. Subtracting
this lower bound gives a contraction of 1−1/n for full ℓ¹ distance.
-/

@[expose] public section

noncomputable section

namespace Cerny

theorem FiniteLaw.lone_le_two {σ : Type*} [Fintype σ] (a b : FiniteLaw σ) :
    a.lone b ≤ 2 := by
  calc
    _ ≤ ∑ i, (a.wt i + b.wt i) := by
      apply Finset.sum_le_sum
      intro i _
      exact abs_le.mpr ⟨by linarith only [a.nonneg i], by linarith only [b.nonneg i]⟩
    _ = _ := by rw [Finset.sum_add_distrib, a.sum_eq_one, b.sum_eq_one]; norm_num

namespace Scale

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}

theorem route_steps (hc : A.StronglyConnected) (t : ℕ) :
    HasMixer A (t * n) (2 * (1 - 1 / (n : ℝ)) ^ t) := by
  have hn : (1 : ℝ) ≤ n := by
    have h := A.card_pos
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hn₀ := zero_lt_one.trans_le hn
  obtain ⟨e, V, hv, hs⟩ := smoothing_routes hc
  rw [Fintype.card_fin] at hv hs
  have hstep (x : Fin n) :
      ∑ y, |(outputLaw A e V x).wt y - 1 / (n : ℝ)^2| ≤ 1 - 1 / (n : ℝ) := by
    have hlo (y : Fin n) : 1 / (n : ℝ)^2 ≤ (outputLaw A e V x).wt y := by
      simpa only [wordLaw_eq, FiniteLaw.wt_mixture, FiniteLaw.mean_point] using
        hs (FiniteLaw.point x) y
    simp only [fun y => abs_of_nonneg (sub_nonneg.mpr (hlo y)), Finset.sum_sub_distrib,
      (outputLaw A e V x).sum_eq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have he : (n : ℝ) * (1 / (n : ℝ)^2) = 1 / (n : ℝ) := by field_simp
    rw [he]
  induction t with
  | zero =>
    refine ⟨Unit, inferInstance, FiniteLaw.point (), fun _ => [], fun _ => by simp, ?_⟩
    intro x y
    rw [pow_zero, mul_one]
    exact FiniteLaw.lone_le_two _ _
  | succ t ih =>
    obtain ⟨Ω, hΩ, d, W, hw, hm⟩ := ih
    refine ⟨Ω × (Fin n × Fin n), inferInstance, d.prod e, fun i => W i.1 ++ V i.2, ?_, ?_⟩
    · intro i
      rw [List.length_append, Nat.succ_mul]
      exact Nat.add_le_add (hw _) (hv _)
    intro x y
    rw [outputLaw_append, outputLaw_append, pow_succ, ← mul_assoc]
    have hd := sub_nonneg.mpr ((div_le_one hn₀).mpr hn)
    exact (FiniteLaw.lone_mixture_center _ _ _ (fun _ => 1 / (n : ℝ)^2) hstep).trans
      (mul_le_mul_of_nonneg_right (hm x y) hd)

theorem route_mixer (hc : A.StronglyConnected) (hn : 2 ≤ n) :
    HasMixer A (13 * Nat.clog 2 n * n^2) ((n : ℝ) ^ (-12 : ℝ)) := by
  let J := 13 * Nat.clog 2 n
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith only [hn']
  have hx : (1 : ℝ) / n ≤ 1 := (div_le_one hn₀).mpr (by linarith only [hn'])
  have he : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_div_cancel₀ _ hn₀.ne'
  have hg := DFA.geometric_gain (by positivity) hx n he.le
  rw [he] at hg
  have hpow : (1 - 1 / (n : ℝ)) ^ n ≤ 1 / 2 := by linarith only [hg]
  have hm := route_steps hc (J * n)
  rw [mul_assoc, ← sq, Nat.mul_comm J n, pow_mul] at hm
  apply hm.mono le_rfl
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hx) _) hpow J) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [Real.rpow_neg hn₀.le, show (12:ℝ) = ↑(12:ℕ) by norm_num,
    Real.rpow_natCast, ← one_div, div_pow, one_pow, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hp : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  calc
    _ ≤ (n : ℝ) * (n : ℝ)^12 := mul_le_mul_of_nonneg_right hn' (by positivity)
    _ = (n : ℝ) ^ 13 := (pow_succ' _ 12).symm
    _ ≤ ((2 : ℝ) ^ Nat.clog 2 n)^13 := pow_le_pow_left₀ hn₀.le hp _
    _ = _ := by rw [← pow_mul, Nat.mul_comm]

end Scale

end Cerny
