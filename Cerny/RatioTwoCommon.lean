module

public import Cerny.PulseList
public import Mathlib.Tactic.Linarith

/-!
# Physical ratio two, (2). Common neighbours

For a symmetric substochastic matrix J, assume all neighbours of a
site have the same colour. Any row with a neighbour in a small colour
class has mass at most 1/2. Symmetry then bounds the mass leaving all
small classes by the total deficit, without forming the square of J.
-/

@[expose] public section

namespace Cerny.RatioTwo

open Finset Pulse

variable {σ κ : Type*} [DecidableEq κ] {Y : Finset σ} {f : σ → κ}
    {J : σ → σ → ℝ} {K : ℕ} {r : ℝ}

theorem row_deficit
    (hplus : ∀ y ∈ Y, ∀ x ∈ Y, 0 ≤ J y x)
    (hrow : ∀ y ∈ Y, ∑ x ∈ Y, J y x ≤ 1)
    (hcap : ∀ y ∈ Y, ∀ x ∈ Y, J y x ≤ r)
    (hjoint : ∀ y ∈ Y, ∀ x ∈ Y, ∀ z ∈ Y, 0 < J y x → 0 < J y z → f z = f x)
    (hr : 0 ≤ r) (hK : K * r ≤ 1/2)
    (y : σ) (hy : y ∈ Y) :
    ∑ x ∈ small Y f (K+1), J y x ≤ 1 - ∑ x ∈ Y, J y x := by
  classical
  have hsub : small Y f (K+1) ⊆ Y := filter_subset _ _
  by_cases hex : ∃ x ∈ small Y f (K+1), 0 < J y x
  · obtain ⟨x,hx,hxy⟩ := hex
    obtain ⟨hx',hk⟩ := mem_filter.mp hx
    have hs : ∑ z ∈ Y, J y z ≤ 1/2 := by
      calc
        _ = ∑ z ∈ part Y f (f x), J y z := by
          apply (sum_subset (filter_subset _ _) ?_).symm
          intro z hz hne
          by_contra h
          exact hne (mem_filter.mpr ⟨hz, hjoint y hy x hx' z hz hxy
            (lt_of_le_of_ne (hplus y hy z hz) (Ne.symm h))⟩)
        _ ≤ ∑ _z ∈ part Y f (f x), r := sum_le_sum fun z hz =>
          hcap y hy z (mem_filter.mp hz).1
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact le_trans (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)) hr) hK
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun z hz _ => hplus y hy z hz)).trans
      (by linarith only [hs])
  · have hs : ∑ x ∈ small Y f (K+1), J y x ≤ 0 :=
      sum_nonpos fun x hx => le_of_not_gt fun h => hex ⟨x,hx,h⟩
    exact hs.trans (sub_nonneg.mpr (hrow y hy))

theorem common_bound
    (hplus : ∀ y ∈ Y, ∀ x ∈ Y, 0 ≤ J y x)
    (hsym : ∀ y ∈ Y, ∀ x ∈ Y, J y x = J x y)
    (hrow : ∀ y ∈ Y, ∑ x ∈ Y, J y x ≤ 1)
    (hcap : ∀ y ∈ Y, ∀ x ∈ Y, J y x ≤ r)
    (hjoint : ∀ y ∈ Y, ∀ x ∈ Y, ∀ z ∈ Y, 0 < J y x → 0 < J y z → f z = f x)
    (hr : 0 ≤ r) (hK : K * r ≤ 1/2) :
    ((small Y f (K+1)).card : ℝ) ≤ 2 * (Y.card - ∑ y ∈ Y, ∑ x ∈ Y, J y x) := by
  classical
  have hsub : small Y f (K+1) ⊆ Y := filter_subset _ _
  have ha := sum_le_sum (s := Y) (row_deficit hplus hrow hcap hjoint hr hK)
  rw [sum_comm] at ha
  have hb : ∑ x ∈ small Y f (K+1), ∑ y ∈ Y, J x y ≤
      ∑ y ∈ Y, (1 - ∑ x ∈ Y, J y x) :=
    le_trans (sum_le_sum fun x hx => sum_le_sum fun y hy =>
      (hsym x (hsub hx) y hy).le) ha
  have hc := sum_le_sum_of_subset_of_nonneg
    (f := fun y => 1 - ∑ x ∈ Y, J y x) hsub
      (fun y hy _ => sub_nonneg.mpr (hrow y hy))
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hb hc
  linarith only [hb,hc]

end Cerny.RatioTwo
